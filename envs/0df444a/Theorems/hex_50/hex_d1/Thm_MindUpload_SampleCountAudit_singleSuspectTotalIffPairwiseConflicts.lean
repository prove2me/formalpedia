-- Prove2me | Theorems.hex_50.hex_d1.Thm_MindUpload_SampleCountAudit_singleSuspectTotalIffPairwiseConflicts
-- name    : MindUpload.SampleCountAudit.singleSuspectTotalIffPairwiseConflicts
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T06:51:34.014016+00:00
-- url     : https://prove2.me/theorems/50d16584-1609-5f62-ac15-0a08d1a9c0c7
-- title:
--   Which cumulative sample-count logs fit a fixed-rate clock with one suspect reading?
-- statement:
--   An exporter records cumulative integer sample counts $c_i$ at known rational times $t_i$ from a common origin. The proposed sampling rate $r>0$ is rational and constant. Its fractional starting phase $p$ is unknown but fixed, with $0\le p<1$. The model predicts
--   $$
--   c_i=\lfloor r t_i+p\rfloor.
--   $$
--   Include the trusted origin $t_0=c_0=0$. At most one non-origin count can be ignored as suspect; choosing to ignore none is allowed.
--
--   Call a pair of entries $i,j$ incompatible when
--   $$
--   \left|(c_i-c_j)-r(t_i-t_j)\right|\ge 1.
--   $$
--   Prove that the report fits one clock after ignoring at most one non-origin entry if and only if either no incompatible pair exists or some single non-origin entry is incident to every incompatible pair. In particular, individually checking the counts against the origin is not sufficient: for $r=1/4$, the four positive timestamps $1,5,11,15$ and counts $1,2,2,3$ all pass those individual checks, but do not admit a one-entry repair.
--
--   The public Biological and Neuroscience Resources project emphasizes checking EEG sampling-frequency metadata after conversion. This is a diagnostic model for paired timestamps and counts. It does not locate missing samples, estimate time-varying drift, or tell which record was actually in error.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace MindUpload.SampleCountAudit

theorem singleSuspectTotalIffPairwiseConflicts
    (m : ℕ) (t : Fin (m+1) → ℚ) (c : Fin (m+1) → ℤ) (r : ℚ)
    (ht : t 0 = 0) (hc : c 0 = 0) :
    (∃ s : Fin (m+1), ∃ p : ℚ, 0 ≤ p ∧ p < 1 ∧
      ∀ i : Fin (m+1), (i = 0 ∨ i ≠ s) → ⌊r*t i+p⌋ = c i) ↔
    (∃ s : Fin (m+1), ∀ i j : Fin (m+1),
      (i = 0 ∨ i ≠ s) → (j = 0 ∨ j ≠ s) →
      (c i : ℚ)-(c j : ℚ) < 1+r*(t i-t j)) := by sorry

end MindUpload.SampleCountAudit
