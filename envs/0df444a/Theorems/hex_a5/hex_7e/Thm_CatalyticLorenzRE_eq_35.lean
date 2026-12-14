-- Prove2me | Theorems.hex_a5.hex_7e.Thm_CatalyticLorenzRE_eq_35
-- name    : CatalyticLorenzRE.eq_35
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:23.784588+00:00
-- url     : https://prove2.me/theorems/a57ec478-a7de-5c01-9dd6-a4cbb67d774f
-- title:
--   Eq. (35) — HT Rényi divergences (0 < α < ∞): additive with a classical factor, normalized, Lorenz continuous, Rényi associated entropy fully expansible; mixtures likewise
-- statement:
--   **Eq. (35).** For every $0<\alpha<\infty$ the HT Rényi divergence $D_\alpha(A)=\log_2Q_\alpha[h_A]/(\alpha-1)$, $Q_\alpha[h]=1+\alpha(\alpha-1)\int_0^\infty\gamma^{\alpha-2}(h-e)d\gamma$ ($D_1=J[h_A]$) satisfies: $D_\alpha(A\otimes Z)=D_\alpha(A)+D_\alpha(Z)$ for every quantum pair $A$ and finite classical $Z$ (35); $A\otimes Z\succ_LB\otimes Z$ implies $D_\alpha(A)\ge D_\alpha(B)$; $D_\alpha(1\|1)=0$; its classical restriction is Lorenz continuous; its associated entropy is the Rényi entropy $H_\alpha$; $H_\alpha(p\oplus0_m)=H_\alpha(p)$ for every probability vector $p$. For every probability measure $\pi$ on $(0,\infty)$, $\alpha\mapsto D_\alpha(A)$ is $\pi$-integrable and the mixture $\int D_\alpha d\pi$ is normalized, has Lorenz-continuous classical restriction and expansible associated entropy, and is monotone under classical catalysis.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - reading: D₁ = D in (21) → `htRenyi 1 A = J[h_A]` (Frenkel's form (11)); reason: (21) defines D_α for α ≠ 1 and sets D₁ = D; Frenkel's formula (11) identifies D with J[h_A], so the order-one member is J[h_A]
--   - generalization: mixtures "preserve … expansibility" → the mixture's associated entropy is expansible for every distribution (`Expansible`); reason: each H_α is fully expansible and the mixture's entropy is their mixture; implies expansibility on uniform distributions
--   - generalization: fixed probability mixtures of these divergences → adds the conjunct that α ↦ D_α(A) is π-integrable for every pair; reason: the integrability that makes the mixture a real number is stated, so the Bochner integral is the paper's
--   - reading: Rényi entropy H_α (not printed) → H_α(p) = (1−α)⁻¹ log₂ Σ p^α, H₁ Shannon in bits; reason: standard definition [51]
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Eq. (35), p. 7

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Eq. (35)** (arXiv:2607.01712v4, Eq. (35) and the following paragraph, p. 7). For every
`0 < α < ∞` the HT Rényi divergence `D_α` of (21) satisfies `D_α(A ⊗ Z) = D_α(A) + D_α(Z)` for
every quantum pair `A` and classical pair `Z`, hence is monotone under classical catalysis;
`D_α(1‖1) = 0`; its classical restriction is Lorenz continuous; its associated entropy is the Rényi
entropy `H_α`, which satisfies `H_α(p ⊕ 0_m) = H_α(p)` for every probability vector `p`. Fixed
probability mixtures over `α ∈ (0,∞)` preserve normalization, classical Lorenz continuity and
expansibility, and remain monotone under classical catalysis. -/
theorem eq_35 :
    (∀ α : ℝ, 0 < α →
      (∀ A : Pair, A.IsQ → ∀ Z : CPair, Z.IsFin →
        htRenyi α (A.tensor Z.toPair) = htRenyi α A + htRenyi α Z.toPair) ∧
      (∀ A B : Pair, A.IsQ → B.IsQ → ∀ Z : CPair, Z.IsFin →
        LorenzGE (A.tensor Z.toPair) (B.tensor Z.toPair) → htRenyi α B ≤ htRenyi α A) ∧
      htRenyi α unitPair = 0 ∧ LorenzCont (restr (htRenyi α)) ∧
      (∀ (d : ℕ) (p : Fin d → ℝ), IsProb p →
        assocEntropy (restr (htRenyi α)) d p = renyiEntropy α p) ∧
      (∀ (d m : ℕ) (p : Fin d → ℝ), IsProb p →
        renyiEntropy α (Fin.append p (fun _ : Fin m => (0 : ℝ))) = renyiEntropy α p) ∧
      Expansible (restr (htRenyi α))) ∧
    (∀ π : Measure ℝ, IsProbOnPos π →
      (∀ A : Pair, A.IsQ → Integrable (fun α => htRenyi α A) π) ∧
      htRenyiMix π unitPair = 0 ∧ LorenzCont (restr (htRenyiMix π)) ∧
      Expansible (restr (htRenyiMix π)) ∧
      ∀ A B : Pair, A.IsQ → B.IsQ → ∀ Z : CPair, Z.IsFin →
        LorenzGE (A.tensor Z.toPair) (B.tensor Z.toPair) → htRenyiMix π B ≤ htRenyiMix π A) := by sorry

end CatalyticLorenzRE
