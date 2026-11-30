-- Prove2me | Theorems.hex_8c.hex_a6.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_cond
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_cond
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:12:00.941303+00:00
-- url     : https://prove2.me/theorems/8ca6d5cd-1ade-4025-9f6f-2d77de4e5b5b
-- title:
--   JDB: ra cond
-- statement:
--   The JDB construction uses the ra cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L16-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L16-L85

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

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_cond {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) :
    2 * D.host.v ≤ L.sc.b ∧ 2 * (D.R.k : ℝ) ≤ L.sc.b := by sorry
