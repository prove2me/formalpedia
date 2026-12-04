-- Prove2me | Theorems.hex_db.hex_14.Thm_PositivityTheory_CW_e2d
-- name    : PositivityTheory.CW.e2d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:28.611212+00:00
-- url     : https://prove2.me/theorems/db14975a-acff-5f93-8464-445db49d0781
-- title:
--   CW: e2d
-- statement:
--   The CW construction uses the e2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasimirNonnegativeSymmetric.lean#L89-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasimirNonnegativeSymmetric.lean#L89-L131

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_6f.hex_13.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasimirNonnegativeSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open SeminormApproximation

theorem PositivityTheory.CW.e2d : SobolevBoundedPairing := by sorry
