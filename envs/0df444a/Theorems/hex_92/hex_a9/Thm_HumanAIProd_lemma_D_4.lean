-- Prove2me | Theorems.hex_92.hex_a9.Thm_HumanAIProd_lemma_D_4
-- name    : HumanAIProd.lemma_D_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:52.051262+00:00
-- url     : https://prove2.me/theorems/92a9cb98-1172-5670-a082-f0a59ddb2fdf
-- title:
--   Lemma D.4 — ω ≥ 0, q < 1/2: threshold ã ∈ (0, 1/β − s̃) for non-monotonic effort when ā < 1/β − s̃
-- statement:
--   Let $p(x)=\min(1,\beta x)$, $c(e)=\gamma e$ with $\beta>\gamma>0$, and $v(s)\in[1/2,1]$ (weakly) increasing, concave and differentiable with $v(0)=1/2$. Suppose $\omega\ge0$, $0<q<1/2$, and that the critical skill $\tilde s$ is finite with $\tilde s<1/\beta$.
--   1. If $\tilde s+\frac{(1-2q)v(\tilde s)+q}{(1-2q)v'(\tilde s)}<\frac1\beta$, there is $\tilde a\in(0,\frac1\beta-\tilde s)$ such that $e^\star_v(s,\bar a,q)$ is non-monotonic in $s$ for every $\tilde a<\bar a<\frac1\beta-\tilde s$ and (weakly) decreasing in $s$ for every $0\le\bar a\le\tilde a$.
--   2. Otherwise, $e^\star_v(s,\bar a,q)$ is (weakly) decreasing in $s$ for every $0\le\bar a<\frac1\beta-\tilde s$.
--
--   Differences from the source:
--   - encoding: p(x) = min(1, βx) on x ≥ 0 → fun x => min 1 (β * x) on ℝ; reason: only evaluated at x ≥ 0
--   - encoding: s̃ = v⁻¹(·) with v⁻¹(y) = ∞ when y is not achieved (footnote 11), s̃ < 1/β → a finite st that is the least s ≥ 0 with v(s) ≥ the crossing level (IsCritSkill), and st < 1/β; reason: the crossing point; Lemmas D.4–D.5 assume v only weakly increasing, so v⁻¹ is read as the first crossing
--   - encoding: s̃ + ((1 − 2q)v(s̃) + q)/((1 − 2q)v'(s̃)) < 1/β → (1 − 2q)v(s̃) + q < (1/β − s̃)(1 − 2q)v'(s̃); reason: equivalent when v'(s̃) > 0 (q < 1/2); when v'(s̃) = 0 the quotient is undefined (+∞) and both forms are false
--   - reading: 'e⋆_v decreasing in s' → AntitoneOn (s ↦ e⋆_v(s, ā, q)) [0, ∞) (weak); reason: e⋆_v is 0 for all s ≥ 1/β, so only the weak reading can hold; the proofs (pp. 43, 45) use it weakly
--   - encoding: 'non-monotonic in s' → neither MonotoneOn nor AntitoneOn on [0, ∞); reason: skills are ≥ 0 (v is defined on [0, ∞))
--   - reading: q (Section 5: 0 < q < 1, Theorem 3 and Lemma 5.4) → 0 < q (with q < 1/2 from the lemma); reason: the lemmas state only q < 1/2; they serve the proof of Lemma 5.4, where 0 < q < 1
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma D.4, p. 42

import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set

/-- Lemma D.4 (arXiv:2605.11350v2, p. 42). Let `p(x) = min(1, βx)`, `c(e) = γe` with `β > γ > 0`,
`v(s) ∈ [1/2, 1]` (weakly) increasing, concave and differentiable with `v(0) = 1/2`, `ω ≥ 0`,
`0 < q < 1/2`, and let the critical skill `s̃` be finite with `s̃ < 1/β`.
1. If `s̃ + ((1 − 2q)v(s̃) + q)/((1 − 2q)v'(s̃)) < 1/β` (multiplied out), there is
   `ã ∈ (0, 1/β − s̃)` such that `e⋆_v(·, ā, q)` is non-monotonic for every `ã < ā < 1/β − s̃` and
   (weakly) decreasing in `s` for every `0 ≤ ā ≤ ã`.
2. Otherwise `e⋆_v(·, ā, q)` is (weakly) decreasing in `s` for every `0 ≤ ā < 1/β − s̃`. -/
theorem lemma_D_4 (β γ q : ℝ) (v : ℝ → ℝ) (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q)
    (hv : IsAccuracyWeak v) (hω : 0 ≤ omega β γ q) (hq : q < 1 / 2)
    (st : ℝ) (hst : IsCritSkill v β γ q st) (hst1 : st < 1 / β) :
    ((1 - 2 * q) * v st + q < (1 / β - st) * ((1 - 2 * q) * deriv v st) →
        ∃ atil : ℝ, 0 < atil ∧ atil < 1 / β - st ∧
          (∀ abar, atil < abar → abar < 1 / β - st →
            NonMonotonic (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q)) ∧
          (∀ abar, 0 ≤ abar → abar ≤ atil →
            AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0))) ∧
      (¬ ((1 - 2 * q) * v st + q < (1 / β - st) * ((1 - 2 * q) * deriv v st)) →
        ∀ abar, 0 ≤ abar → abar < 1 / β - st →
          AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0)) := by sorry

end HumanAIProd
