-- Prove2me | Theorems.hex_95.hex_b6.Thm_Formalism_MainNotions_LiftingTheory_wach_exponent_bound_of_kills
-- name    : Formalism.MainNotions.LiftingTheory.wach_exponent_bound_of_kills
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:12.867018+00:00
-- url     : https://prove2.me/theorems/95b6f054-6b4c-500b-8b4b-9d5fd1411d8d
-- title:
--   Lifting Theory: wach exponent bound of kills
-- statement:
--   The Lifting Theory construction uses the wach exponent bound of kills property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LiftingTheory.lean#L550-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LiftingTheory.lean#L550-L551

import Mathlib
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ef.hex_80.Def_Formalism_LagrangeIdealLifts_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.LiftingTheory.wach_exponent_bound_of_kills (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (hX : WachKillsQuotients D HW F) (h2 : WachExponentRecursionAll D HW F) : WachExponentUpperBound D HW F := by sorry
