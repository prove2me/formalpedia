-- Prove2me | Theorems.hex_81.hex_5b.Thm_ElliottHalberstam_decoupleConst_le
-- name    : ElliottHalberstam.decoupleConst_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:39:50.135963+00:00
-- url     : https://prove2.me/theorems/815bc0e4-8aa5-555f-9a68-48e416edb51b
-- title:
--   The decoupling constant is at most 2 + log P
-- statement:
--   For $P \ge 1$, the decoupling constant
--   $$\mathrm{decoupleConst}(P) = 1 + \frac2P\sum_{t \in \mathbb{Z}/P,\ t\ne0} |1 - e(-t/P)|^{-1}$$
--   satisfies $\mathrm{decoupleConst}(P) \le 2 + \log P$.
--
--   _Role:_ shows the loss from decoupling is only logarithmic.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L214-L256

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.decoupleConst_le : decoupleConst P ≤ 2 + Real.log P := by sorry
