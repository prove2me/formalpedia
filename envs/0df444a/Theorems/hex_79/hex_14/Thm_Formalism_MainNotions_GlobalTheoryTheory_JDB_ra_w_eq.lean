-- Prove2me | Theorems.hex_79.hex_14.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_w_eq
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_w_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:01:43.939144+00:00
-- url     : https://prove2.me/theorems/7914824b-40cb-599c-8cb0-a0099af21379
-- title:
--   JDB: ra w eq
-- statement:
--   The JDB construction uses the ra w eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L380-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L380-L395

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_w_eq {D : D7} (L : SizeData₂ D) :
    Real.log (L.sc.w'' D.R.n) = L.sc.L - L.sc.x ^ (L.sc.eps / 3) - Real.log (D.R.n : ℝ) := by sorry
