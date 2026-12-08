-- Prove2me | Theorems.hex_74.hex_b5.Thm_CatalyticLorenzRE_appE_classical_endpoints
-- name    : CatalyticLorenzRE.appE_classical_endpoints
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:23.590525+00:00
-- url     : https://prove2.me/theorems/74b5314b-6c2f-5a91-9ff2-c54ea573570d
-- title:
--   Appendix E b — Theorem 7 and the forward direction of (31) with catalytic monotonicity imposed only on comparisons with a classical endpoint
-- statement:
--   **Appendix E b.** (1) Let $\mathbb D$ be a real-valued functional on finite-dimensional pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, normalized, with Lorenz-continuous classical restriction and associated entropy expansible on uniform distributions, and suppose $A\succ^*_LB\Rightarrow\mathbb D(A)\ge\mathbb D(B)$ only when $A$ or $B$ is classical (including comparisons of two classical pairs). Then $\mathbb D=D$ (Umegaki) on every such pair. (2) Under Lorenz continuity of the classical restriction and the same restricted catalytic monotonicity alone, $\mathbb D=g\circ D$ for a continuous nondecreasing $g:[0,\infty)\to\mathbb R$.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: D(ρ‖σ) = Tr ρ(log₂ ρ − log₂ σ) (3) → `umegaki A = (Re Tr ρ ln ρ − Re Tr ρ ln σ)/ln 2`, matrix logarithms by functional calculus with ln 0 := 0; reason: under supp ρ ⊆ supp σ this is the paper's finite value (logarithms on supports)
--   - encoding: (29) for all k, m ∈ ℕ → k ⩾ 1, m ⩾ 0 (`ExpansibleUnif`, with `Fin.append` for u_k ⊕ 0_m); reason: u_k is defined only for k ⩾ 1; m = 0 is trivial
--   - encoding: g : [0, ∞) → ℝ continuous nondecreasing → g : ℝ → ℝ with `ContinuousOn g (Ici 0)` and `MonotoneOn g (Ici 0)`; reason: D ⩾ 0 on every pair, so only g on [0,∞) enters; every g on [0,∞) extends to ℝ
--   - reading: "classical endpoint" → `Pair.IsClassical`: both matrices diagonal in the standard basis; reason: the paper's embedding X = (p,q) ↦ (diag p, diag q); monotonicity assumed for the fewest comparisons, so the statement also covers the reading "commuting"
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Appendix E b (classical endpoints), p. 31

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Appendix E b** (Which source and target pairs are needed; arXiv:2607.01712v4, App. E b, p. 31;
p. 7). The conclusion of Theorem 7, and the structural form (31), hold when catalytic Lorenz
monotonicity is imposed only on comparisons `A ≻*_L B` in which `A` or `B` is classical (including
comparisons between two classical pairs); `𝔻` is still defined on all pairs. -/
theorem appE_classical_endpoints :
    (∀ D : Pair → ℝ, D unitPair = 0 → LorenzCont (restr D) → ExpansibleUnif (restr D) →
      IsCatMonoClassicalEndpoint D → ∀ A : Pair, A.IsQ → D A = umegaki A) ∧
    ∀ D : Pair → ℝ, LorenzCont (restr D) → IsCatMonoClassicalEndpoint D →
      ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) ∧ MonotoneOn g (Set.Ici 0) ∧
        ∀ A : Pair, A.IsQ → D A = g (umegaki A) := by sorry

end CatalyticLorenzRE
