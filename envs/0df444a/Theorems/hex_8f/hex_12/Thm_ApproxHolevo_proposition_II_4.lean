-- Prove2me | Theorems.hex_8f.hex_12.Thm_ApproxHolevo_proposition_II_4
-- name    : ApproxHolevo.proposition_II_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:28.158485+00:00
-- url     : https://prove2.me/theorems/8f12c4b2-bce5-5b39-9b46-f26298e73769
-- title:
--   Proposition II.4: for jointly covariant channels, $\mathbf D(\mathcal N\Vert\mathcal M)$ is a supremum over pure inputs whose reduced state is invariant under the symmetrizing channel
-- statement:
--   Let $\mathcal N_{A\to B},\mathcal M_{A\to B}$ be quantum channels that are jointly covariant with respect to unitary representations $\{(U_A(g),V_B(g))\}_{g\in G}$ of a finite group $G$. Then for every generalized divergence $\mathbf D$
--   $$\mathbf D(\mathcal N\Vert\mathcal M)=\sup_{\psi_{RA}}\mathbf D(\mathcal N_{A\to B}(\psi_{RA})\Vert\mathcal M_{A\to B}(\psi_{RA})),$$
--   where the supremum is over all pure states $\psi_{RA}$ ($R\cong A$) such that $\psi_A=\frac1{|G|}\sum_{g\in G}U_A(g)\psi_AU_A(g)^\dagger$: it suffices to optimize over pure inputs whose reduced state is invariant under the symmetrizing channel.
--
--   Differences from the source:
--   - reading: a group G (with averages 1/|G|) → a finite group G (Fintype); reason: |G| and finite sums over G appear in the statement and its definitions
--   - reading: pure states ψ_RA with an unspecified reference R → references R ≅ A (R = A); reason: Definition II.2 notes R ≅ A suffices; equality with this smaller index set implies it for every larger reference
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: a generalized divergence D: D × P → ℝ monotone under quantum channels (Definition II.1) → a structure giving D on every finite type with data processing under every channel between any two finite types; reason: Definition II.1 on generic Hilbert spaces; cross-system monotonicity is what the paper uses for isometric and tensor invariance
--   - encoding: D(N‖M) = sup over mixed ρ_RA with arbitrarily large R (Definition II.2) → EReal supremum over states on ℂ^r ⊗ A for every r; reason: the supremum can be +∞; every finite reference is some ℂ^r
--   - encoding: the restricted supremum → EReal supremum over pure ψ on A ⊗ A with invariant reduced state; reason: the supremum can be +∞
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Proposition II.4, p. 5

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_0d.hex_5a.Def_ApproxHolevo_Divergence
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Proposition II.4**, arXiv:1709.01111v3, p. 5. Let `N, M : A → B` be channels jointly covariant
with respect to unitary representations `{(U_A(g), V_B(g))}_{g ∈ G}` of a finite group `G`. Then
for every generalized divergence `D`, `D(N‖M) = sup_{ψ_{RA}} D(N(ψ_{RA}) ‖ M(ψ_{RA}))`, the
supremum over pure states `ψ_{RA}` (`R ≅ A`) whose reduced state is invariant under the
symmetrizing channel: `ψ_A = (1/|G|) ∑_g U_A(g) ψ_A U_A(g)†`. -/
theorem proposition_II_4 (Dv : GenDivergence) {G A B : Type} [Group G] [Fintype G]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : G →* Matrix.unitaryGroup A ℂ) (V : G →* Matrix.unitaryGroup B ℂ)
    (N M : Matrix A A ℂ → Matrix B B ℂ) (hN : IsChannel N) (hM : IsChannel M)
    (hcN : IsCovariant (fun g => (U g : Matrix A A ℂ)) (fun g => (V g : Matrix B B ℂ)) N)
    (hcM : IsCovariant (fun g => (U g : Matrix A A ℂ)) (fun g => (V g : Matrix B B ℂ)) M) :
    chanDiv Dv N M =
      ⨆ (ψ : Matrix (A × A) (A × A) ℂ) (_ : IsPureState ψ ∧
          ((Fintype.card G : ℂ)⁻¹) • ∑ g, (U g : Matrix A A ℂ) * ptraceL ψ * (U g : Matrix A A ℂ)ᴴ =
            ptraceL ψ),
        ((Dv.D (idTensor N ψ) (idTensor M ψ) : ℝ) : EReal) := by sorry

end ApproxHolevo
