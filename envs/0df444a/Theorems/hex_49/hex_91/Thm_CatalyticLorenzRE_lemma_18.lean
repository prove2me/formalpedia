-- Prove2me | Theorems.hex_49.hex_91.Thm_CatalyticLorenzRE_lemma_18
-- name    : CatalyticLorenzRE.lemma_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:22.895301+00:00
-- url     : https://prove2.me/theorems/4991118b-2f5e-5a63-a6ed-4c0c3235f254
-- title:
--   Lemma 18 — 𝔾[h_{A⊗C}] = 𝔾[h_A ⊙ h_C], also inside every common convex mixture
-- statement:
--   **Lemma 18.** Let $\mathbb D$ be a real-valued catalytically Lorenz monotone functional on finite-dimensional pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ whose classical restriction is Lorenz continuous, and $\mathbb G$ a pointwise monotone functional on admissible curves, uniformly continuous on sectors, with $\mathbb D(A)=\mathbb G[h_A]$. For any two pairs $A,C$: $\mathbb G[h_{A\otimes C}]=\mathbb G[h_A\odot h_C]$ (D.22), and for every admissible $k$ and $0\le t\le1$, $\mathbb G[(1-t)k+t(h_A\odot h_C)]=\mathbb G[(1-t)k+th_{A\otimes C}]$ (D.23).
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: standing hypotheses of Appendix D (p. 18): 𝔻 catalytically Lorenz monotone with Lorenz-continuous classical restriction, 𝔾 its curve functional (20) → explicit binders `IsCatMono D`, `LorenzCont (restr D)`, `IsRegularCurveFun G`, `Represents D G`; reason: the section preamble's assumptions as hypotheses (trap 19); a 𝔾 with these properties is determined on admissible curves, so quantifying over it is faithful
--   - encoding: 𝔾 defined on admissible curves h : [0,∞) → [0,1] → `G : (ℝ → ℝ) → ℝ`, its properties stated only for admissible inputs (`IsRegularCurveFun`); reason: only values on admissible curves enter; two admissible functions equal on [0,∞) have equal 𝔾 by pointwise monotonicity
--   - encoding: h ⊙ k for arbitrary admissible curves "by uniform classical approximation" (Definition 17) → `cprod h k γ` = the common limit of (h_{X_n} ⊙ h_{Y_n})(γ) over all approximating sequences in fixed sectors (`ProdLimit`), 0 if none; reason: the paper's definition; existence and independence of the limit are the conjuncts of `classical_product_props`, not built into the definition
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 18, p. 22

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 18** (arXiv:2607.01712v4, Lemma 18, (D.22)-(D.23), p. 22). Under the standing hypotheses
of Appendix D (`𝔻` catalytically Lorenz monotone with Lorenz-continuous classical restriction, `𝔾`
its curve functional: pointwise monotone, uniformly continuous on sectors, `𝔻(A) = 𝔾[h_A]`): for
any two state pairs `A, C`, `𝔾[h_{A⊗C}] = 𝔾[h_A ⊙ h_C]`, and for every admissible `k` and
`0 ⩽ t ⩽ 1`, `𝔾[(1-t)k + t(h_A ⊙ h_C)] = 𝔾[(1-t)k + t h_{A⊗C}]`. -/
theorem lemma_18 (D : Pair → ℝ) (G : (ℝ → ℝ) → ℝ) (hcat : IsCatMono D) (hcont : LorenzCont (restr D))
    (hG : IsRegularCurveFun G) (hrep : Represents D G)
    (A C : Pair) (hA : A.IsQ) (hC : C.IsQ) :
    G (A.tensor C).hockey = G (cprod A.hockey C.hockey) ∧
    ∀ k : ℝ → ℝ, IsAdmissible k → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G (fun γ => (1 - t) * k γ + t * cprod A.hockey C.hockey γ) =
        G (fun γ => (1 - t) * k γ + t * (A.tensor C).hockey γ) := by sorry

end CatalyticLorenzRE
