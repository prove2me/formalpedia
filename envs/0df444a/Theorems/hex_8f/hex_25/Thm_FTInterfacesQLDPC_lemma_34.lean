-- Prove2me | Theorems.hex_8f.hex_25.Thm_FTInterfacesQLDPC_lemma_34
-- name    : FTInterfacesQLDPC.lemma_34
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:42.733494+00:00
-- url     : https://prove2.me/theorems/8f25c4d3-4834-58fe-8bd0-396c14527132
-- title:
--   Lemma 34 — doubly exponential failure probability across levels (corrected: $c\,\delta_{th}\le1$)
-- statement:
--   Assume the standing assumptions of Section 4 (in particular $m_1=1$ and $m_r=2m_{r-1}$). Let $\lambda,c,c'>0$, let $p_3$ be a polynomial and $\delta_{\rm th}>0$ with $c\,\delta_{\rm th}\le1$, and let
--   $$\tau_r(\delta)=\lambda\,p_3(m_{r-1})\,(c\delta)^{c'm_{r-1}}$$
--   be the failure bound (57) of the interface $\Gamma_{r,r-1}$. Then there is $\bar r(\delta,\bar\delta)\in\mathbb N$, positive, non-decreasing in $\delta\in(0,\delta_{\rm th})$ and non-increasing in $\bar\delta>0$, such that for every $0<\delta<\delta_{\rm th}$, every $\bar\delta>0$ and every $r>\bar r(\delta,\bar\delta)$,
--   $$\tau_r(\delta)\le\bar\delta^{\,2^{\,r-\bar r(\delta,\bar\delta)}}\qquad(111).$$
--
--   The failure probability of one level of the interface thus decays doubly exponentially in the level, which drives the tree analysis of Section 5.5.
--
--   **Formalization Note** "Increasing" and "decreasing" are read as monotone (non-strict), as for the smallest admissible $\bar r$ used in the proof.
--
--   Differences from the source:
--   - correction: the threshold δ_th and τ_r from Lemma 26, for any δ < δ_th → τ_r(δ) = λ p₃(m_{r−1}) (cδ)^{c' m_{r−1}} for arbitrary constants λ, c, c' > 0, polynomial p₃ and a threshold with c δ_th ≤ 1; reason: if c δ ≥ 1 for some δ < δ_th, τ_r(δ) does not tend to 0 (c = 1, δ = 3/2 < δ_th = 2 gives τ_r ≥ λ p₃(m_{r−1}) → ∞ for p₃ = 1) and no r̄ exists; the proof (eq. (112)) uses cδ < 1, and since the constants of Lemma 26 are existential its threshold can always be lowered to 1/c; excluded: thresholds with c δ_th > 1
--   - reading: r̄(δ, δ̄) > 0, increasing in δ and decreasing in δ̄ → r̄ : ℝ → ℝ → ℕ, positive, MonotoneOn in δ on (0, δ_th), AntitoneOn in δ̄ on (0, ∞); reason: the proof takes the smallest admissible integer r̄, which is monotone but not strictly
--   - encoding: any δ̄ > 0, any δ < δ_th → δ̄ > 0 and 0 < δ < δ_th; reason: Def. 11 takes δ > 0
--   - generalization: an efficient (polynomial-time) classical decoder → decoders computed by Boolean circuits over {AND, XOR, NOT, 1} of size at most A n_r^k + A; reason: a polynomial-time decoder has polynomial-size circuits, so the Lean hypothesis is implied by the paper's and the statement covers more; the construction only needs the decoding as a poly-size circuit
-- source:
--   arXiv:2602.16948v2, Lemma 34, p. 45

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

namespace FTInterfacesQLDPC

/-- Lemma 34 (arXiv:2602.16948v2, p. 45), with the threshold of Lemma 26 taken at most `1/c`.
Let `τ_r(δ) = λ p₃(m_{r-1}) (c δ)^{c' m_{r-1}}` be the failure bound of eq. (57) for `Γ_{r,r-1}`
(constants `λ, c, c' > 0`, polynomial `p₃`, threshold `δ_th > 0` with `c δ_th ≤ 1`). Then there is
`r̄(δ, δ̄) ∈ ℕ`, positive, non-decreasing in `δ ∈ (0, δ_th)` and non-increasing in `δ̄ > 0`, such
that `τ_r(δ) ≤ δ̄^{2^{r - r̄}}` for all `r > r̄(δ, δ̄)`. -/
theorem lemma_34 (S : Setting) (hS : S.Holds) (p₃ : Polynomial ℝ) (lam c c' δth : ℝ)
    (hlam : 0 < lam) (hc : 0 < c) (hc' : 0 < c') (hδth : 0 < δth) (hcδ : c * δth ≤ 1) :
    ∃ rbar : ℝ → ℝ → ℕ,
      (∀ δ, 0 < δ → δ < δth → ∀ δbar, 0 < δbar → 0 < rbar δ δbar ∧
        ∀ r : ℕ, rbar δ δbar < r →
          lam * p₃.eval (S.fam.m (r - 1) : ℝ) * (c * δ) ^ (c' * S.fam.m (r - 1)) ≤
            δbar ^ (2 ^ (r - rbar δ δbar))) ∧
      (∀ δbar, 0 < δbar → MonotoneOn (fun δ => rbar δ δbar) (Set.Ioo 0 δth)) ∧
      (∀ δ, 0 < δ → δ < δth → AntitoneOn (fun δbar => rbar δ δbar) (Set.Ioi 0)) := by sorry

end FTInterfacesQLDPC
