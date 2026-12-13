-- Prove2me | Theorems.hex_bb.hex_fb.Thm_QNonlinSingle_lemma_S21
-- name    : QNonlinSingle.lemma_S21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:25.473117+00:00
-- url     : https://prove2.me/theorems/bbfb8323-a73e-5d68-851c-da535229ee5c
-- title:
--   Lemma S21 — two eigenvalue templates with equal power sums below t
-- statement:
--   For every integer $t\ge2$ and $b\in\{0,1\}$, the templates $\lambda^{(b)}_j=(1+\cos((2j+b)\pi/t))/t$, $j=0..t-1$, are nonnegative and sum to one; their power sums satisfy $p^{(0)}_k=p^{(1)}_k=t^{1-k}2^{-k}\binom{2k}{k}$ for $1\le k<t$, $p^{(b)}_t=t^{1-t}2^{-t}[\binom{2t}{t}+2(-1)^b]$, and $\Delta_t:=p^{(0)}_t-p^{(1)}_t=2(2t)^{1-t}>0$.
--
--   Differences from the source:
--
--   - encoding: b ∈ {0, 1} → b : Fin 2; reason: relabelling
-- source:
--   arXiv:2605.09958v2, Lemma S21, SM p. 40 (PDF 50)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_d0.hex_ea.Def_QNonlinSingle_LowerBound
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S21, SM p. 40 (PDF 50): the templates
`λ^{(b)}_j = (1 + cos((2j+b)π/t))/t` (`j = 0, …, t−1`, `b ∈ {0,1}`) are nonnegative and sum to
one; `p^{(0)}_k = p^{(1)}_k = t^{1−k}2^{−k} binom(2k,k)` for `1 ≤ k < t`;
`p^{(b)}_t = t^{1−t}2^{−t}[binom(2t,t) + 2(−1)^b]`; `Δ_t := p^{(0)}_t − p^{(1)}_t = 2(2t)^{1−t} > 0`. -/
theorem lemma_S21 (t : ℕ) (ht : 2 ≤ t) :
    (∀ b : Fin 2, (∀ j, 0 ≤ template t b j) ∧ ∑ j, template t b j = 1) ∧
    (∀ b : Fin 2, ∀ k : ℕ, 1 ≤ k → k < t →
      templateMoment t b k = (t : ℝ) ^ (1 - (k : ℤ)) * 2 ^ (-(k : ℤ)) * ((2 * k).choose k : ℝ)) ∧
    (∀ b : Fin 2, templateMoment t b t =
      (t : ℝ) ^ (1 - (t : ℤ)) * 2 ^ (-(t : ℤ)) * (((2 * t).choose t : ℝ) + 2 * (-1) ^ (b : ℕ))) ∧
    templateMoment t 0 t - templateMoment t 1 t = 2 * (2 * (t : ℝ)) ^ (1 - (t : ℤ)) ∧
    0 < 2 * (2 * (t : ℝ)) ^ (1 - (t : ℤ)) := by sorry

end QNonlinSingle
