-- Prove2me | Theorems.hex_55.hex_4b.Thm_SelectionBiasReg_corollary_B_2
-- name    : SelectionBiasReg.corollary_B_2
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:03.763562+00:00
-- url     : https://prove2.me/theorems/554b9c93-6bbc-5e65-9525-512a2d705ffc
-- title:
--   Corollary B.2 — internal cover $N\subseteq\Theta$ with $|N|\le M(\varepsilon)$ at TV radius $2\varepsilon$
-- statement:
--   Under the hypotheses of Theorem B.1, for every joint class $\Theta\subseteq F\times S\times D\times Q$ there is a finite $N\subseteq\Theta$ with $|N|\le M(\varepsilon)$ such that every $\theta\in\Theta$ has some $\bar\theta\in N$ with $d_{TV}(C_\theta,C_{\bar\theta})\le2\varepsilon$.
--
--   Differences from the source:
--   - reading: $|N|\le M(\varepsilon)$, the size of Theorem B.1's cover → $|N|$ at most the TV covering number of the family and at most $N_FN_SN_DN_Q$; reason: both quantities the paper calls $M(\varepsilon)$ are bounded
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
--   - encoding: feature space $\mathcal X\subseteq\mathbb R^d$ (the reference law $\mu$ lives on $\mathbb R^d\times\mathbb R$) → $\mathcal X=\mathbb R^d$; reason: a class on $\mathcal X\subseteq\mathbb R^d$ embeds by extending every regressor and selector by one fixed function off $\mathcal X$ and every law by zero mass there; distances, covering numbers and censored laws are unchanged
--   - encoding: $\sigma$-smoothness $P(z)\le\mu_0(z)/\sigma$ on $\mathrm{supp}(P)$ → $P(A)\le\mu_0(A)/\sigma$ for measurable $A$; reason: same condition for laws with densities
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Corollary B.2, p. 55

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Corollary B.2 (Internal cover for a joint concept class)** (Kher, Lee, Mehrotra and
Zampetakis, arXiv:2609.38608v1, Corollary B.2, p. 55). Under the hypotheses of Theorem B.1, fix
any joint concept class `Θ ⊆ F × S × D × Q`. There is a finite set `N ⊆ Θ` with `|N| ≤ M(ε)` such
that for every `θ ∈ Θ` some `θ̄ ∈ N` satisfies `d_TV(C_θ, C_θ̄) ≤ 2ε`.

**Formalization Note.** `M(ε)` is the size of the TV `ε`-cover of `C(F, S, D, Q)` of Theorem B.1;
both readings of the bound are stated: `|N|` is at most the TV covering number of the family at
scale `ε` and at most `N_F · N_S · N_D · N_Q`. -/
theorem corollary_B_2 {d : ℕ} (ε σ η LQ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hη : 0 < η) (hη1 : η < 1) (hL : 0 < LQ) (μ : Measure (Rd d × ℝ))
    [IsProbabilityMeasure μ] (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (hF : coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F ≠ ⊤)
    (hS : coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) S ≠ ⊤)
    (hD : coverNum tvDistE (η / 24 * ε) D ≠ ⊤)
    (hQ : coverNum tvDistQ (η * ε / 48) Q ≠ ⊤)
    (hA1 : Assumption1 F D Q μ σ LQ) (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian F S D Q) :
    ∃ N : Finset (Tuple (Rd d)), (↑N : Set (Tuple (Rd d))) ⊆ Θ ∧
      (N.card : ℕ∞) ≤ coverNum tvDistE ε (Tuple.law '' cartesian F S D Q) ∧
      (N.card : ℕ∞) ≤ coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F *
        coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) S *
        coverNum tvDistE (η / 24 * ε) D * coverNum tvDistQ (η * ε / 48) Q ∧
      ∀ θ ∈ Θ, ∃ θ' ∈ N, tvDist θ.law θ'.law ≤ 2 * ε := by sorry

end SelectionBiasReg
