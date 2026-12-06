-- Prove2me | Theorems.hex_78.hex_a6.Thm_ssc_d1_hermite_loss
-- name    : ssc_d1_hermite_loss
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.26051+00:00
-- url     : https://prove2.me/theorems/78a625d1-550a-502b-90a5-22850dd0c302
-- title:
--   The tapered multiplicities contribute at most six h D lost powers of two
-- statement:
--   For the clipped multiplicity profile $q(i)=h\max(0,u-i)$, the weighted difference sum $D\sum_{j=1}^m j2^{-j}(q(i+j)-q(i))$ is at least $-6Dh$. The proof uses the exact finite second-moment formula for the geometric weights.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, tapered precision loss. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem ssc_d1_hermite_loss (u i m h D : ℕ) :
    -(6*(D:ℚ)*h) ≤ (D:ℚ) * (Finset.range m).sum (fun k =>
      ((k+1:ℕ):ℚ) / (2:ℚ)^(k+1) *
      ((h:ℚ)*((u-(i+(k+1)):ℕ):ℚ) - (h:ℚ)*((u-i:ℕ):ℚ))) := by sorry
