-- Prove2me | Theorems.hex_af.hex_a3.Thm_MindUpload_LagAttenuation_exactTwoLagAttenuationRegion
-- name    : MindUpload.LagAttenuation.exactTwoLagAttenuationRegion
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T18:59:21.271902+00:00
-- url     : https://prove2.me/theorems/afa3f688-64a4-5c85-a179-172600e8de25
-- title:
--   Exact consistency region for two lagged sign moments with independent readout flips
-- statement:
--   In a toy extension of LeanNeuro's observation models, a binary hidden state takes values in $\{-1,1\}$ and switches with the same probability at each step. Its lag-one product expectation is $\lambda\in[-1,1]$ and the lag-two expectation is $\lambda^2$. Each reported sign is then independently flipped with a common probability in $[0,1/2]$, independently of the hidden path. Each nonzero-lag product expectation is attenuated by the same factor $h\in[0,1]$: the square of the mean sign of a single measurement error. The model therefore predicts lag-one and lag-two reported values $c=h\lambda$ and $d=h\lambda^2$.
--
--   Prove that an exact pair $(c,d)$ admits this model if and only if
--   $$c^2\le d\le |c|.$$
--   The statement is about exact product expectations rather than empirical estimates or centered sample autocorrelations. It assumes symmetric hidden-state transitions, independent readout errors and one fixed flip probability; it does not validate those assumptions for neural data.
-- source:
--   https://mind-upload.com/projects/leanneuro/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MindUpload.LagAttenuation

theorem exactTwoLagAttenuationRegion (c d : ℝ) :
    (∃ h l : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ |l| ≤ 1 ∧
      c = h*l ∧ d = h*l^2) ↔ c^2 ≤ d ∧ d ≤ |c| := by sorry

end MindUpload.LagAttenuation
