-- Prove2me | Theorems.hex_94.hex_19.Thm_ApproxHolevo_lemma_II_3
-- name    : ApproxHolevo.lemma_II_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:34.387685+00:00
-- url     : https://prove2.me/theorems/941999e3-8957-5474-8ae1-9734a5b9eb80
-- title:
--   Lemma II.3: divergence at a purification of the group-averaged input dominates the cq-averaged (and, with the direct-sum property, the averaged) divergences of $\mathcal N^g,\mathcal M^g$
-- statement:
--   Let $\mathcal N_{A\to B},\mathcal M_{A\to B}$ be quantum channels and $\{(U_A(g),V_B(g))\}_{g\in G}$ unitaries indexed by a finite set $G$, $p_G$ a probability distribution on $G$, $\rho_A$ a state with purification $\varphi^\rho_{RA}$, $\bar\rho_A=\sum_gp_G(g)U_A(g)\rho_AU_A(g)^\dagger$ with purification $\varphi^{\bar\rho}_{R'A}$, and $\mathcal N^g=\mathcal V^{g\dagger}_B\circ\mathcal N\circ\mathcal U^g_A$ (similarly $\mathcal M^g$). Then for every generalized divergence $\mathbf D$
--   $$\mathbf D(\mathcal N(\varphi^{\bar\rho})\Vert\mathcal M(\varphi^{\bar\rho}))\ge\mathbf D\Big(\sum_gp_G(g)|g\rangle\langle g|_P\otimes\mathcal N^g(\varphi^\rho)\Big\Vert\sum_gp_G(g)|g\rangle\langle g|_P\otimes\mathcal M^g(\varphi^\rho)\Big),$$
--   and, if $\mathbf D$ has the direct-sum property, $\mathbf D(\mathcal N(\varphi^{\bar\rho})\Vert\mathcal M(\varphi^{\bar\rho}))\ge\sum_gp_G(g)\mathbf D(\mathcal N^g(\varphi^\rho)\Vert\mathcal M^g(\varphi^\rho))$.
--
--   Differences from the source:
--   - generalization: unitary representations {(U_A(g), V_B(g))} of a group G → arbitrary families of unitaries indexed by a finite set G (no group structure); reason: the proof uses only that each U_A(g), V_B(g) is unitary; a representation of a finite group is a special case
--   - generalization: φ^ρ and φ^ρ̄ purify on the same reference R → the purifications may use different references R and R′; reason: the isometry W_{R→PR} of the proof becomes a channel R′ → PR mapping φ^ρ̄ to ψ_{PRA}, and data processing gives the same inequality; R′ = R is the printed case
--   - reading: a group G (with averages 1/|G|) → a finite group G (Fintype); reason: |G| and finite sums over G appear in the statement and its definitions
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: a generalized divergence D: D × P → ℝ monotone under quantum channels (Definition II.1) → a structure giving D on every finite type with data processing under every channel between any two finite types; reason: Definition II.1 on generic Hilbert spaces; cross-system monotonicity is what the paper uses for isometric and tensor invariance
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Lemma II.3, p. 4

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
import Definitions.hex_0d.hex_5a.Def_ApproxHolevo_Divergence
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Lemma II.3**, arXiv:1709.01111v3, p. 4. Let `N, M : A → B` be channels, `{(U(g), V(g))}_{g ∈ G}`
unitaries indexed by a finite set `G`, `p_G` a probability distribution on `G`, `ρ_A` a state with
purification `φ^ρ_{RA}`, `ρ̄_A = ∑_g p_G(g) U(g) ρ_A U(g)†` with purification `φ^ρ̄_{R'A}`, and
`N^g = V(g)† ∘ N ∘ U(g)` (similarly `M^g`). Then for every generalized divergence `D`
`D(N(φ^ρ̄) ‖ M(φ^ρ̄)) ≥ D(∑_g p_G(g)|g⟩⟨g|_P ⊗ N^g(φ^ρ) ‖ ∑_g p_G(g)|g⟩⟨g|_P ⊗ M^g(φ^ρ))`,
and, if `D` has the direct-sum property, `D(N(φ^ρ̄) ‖ M(φ^ρ̄)) ≥ ∑_g p_G(g) D(N^g(φ^ρ) ‖ M^g(φ^ρ))`. -/
theorem lemma_II_3 (Dv : GenDivergence) {G A B R R' : Type} [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    [Fintype R'] [DecidableEq R']
    (U : G → Matrix A A ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup A ℂ)
    (V : G → Matrix B B ℂ) (hV : ∀ g, V g ∈ Matrix.unitaryGroup B ℂ)
    (N M : Matrix A A ℂ → Matrix B B ℂ) (hN : IsChannel N) (hM : IsChannel M)
    (p : G → ℝ) (hp : IsProbVec p) (ρ : Matrix A A ℂ) (hρ : IsState ρ)
    (φ : Matrix (R × A) (R × A) ℂ) (hφ : IsPureState φ) (hφρ : ptraceL φ = ρ)
    (φbar : Matrix (R' × A) (R' × A) ℂ) (hφbar : IsPureState φbar)
    (hφbarρ : ptraceL φbar = ∑ g, (p g : ℂ) • (U g * ρ * (U g)ᴴ)) :
    Dv.D (cqState p (fun g => idTensor (twistMap U V N g) φ))
        (cqState p (fun g => idTensor (twistMap U V M g) φ)) ≤
      Dv.D (idTensor N φbar) (idTensor M φbar) ∧
    (HasDirectSum Dv →
      ∑ g, p g * Dv.D (idTensor (twistMap U V N g) φ) (idTensor (twistMap U V M g) φ) ≤
        Dv.D (idTensor N φbar) (idTensor M φbar)) := by sorry

end ApproxHolevo
