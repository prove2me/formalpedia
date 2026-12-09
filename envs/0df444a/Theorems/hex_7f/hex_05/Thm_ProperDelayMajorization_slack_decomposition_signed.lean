-- Prove2me | Theorems.hex_7f.hex_05.Thm_ProperDelayMajorization_slack_decomposition_signed
-- name    : ProperDelayMajorization.slack_decomposition_signed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:12:01.305721+00:00
-- url     : https://prove2.me/theorems/7f055d60-eaf2-5d88-9947-79091ebdf9ec
-- title:
--   Slack decomposition signed: ! ### Section 2: Exact Three-Term Nonnegative Slack Decomposition & Near-Rigidity (Theorem 6.1, Cor 6.2)
-- statement:
--   ! ### Section 2: Exact Three-Term Nonnegative Slack Decomposition & Near-Rigidity (Theorem 6.1, Cor 6.2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProperDelayMajorization.slack_decomposition_signed` from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L221-L223

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.slack_decomposition_signed (sprSum twoNu twoBeta : Int) :
    sprSum - twoBeta = (sprSum - twoNu) + (twoNu - twoBeta) := by sorry
