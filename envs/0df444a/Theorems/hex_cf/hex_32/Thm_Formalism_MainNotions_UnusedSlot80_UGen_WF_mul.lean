-- Prove2me | Theorems.hex_cf.hex_32.Thm_Formalism_MainNotions_UnusedSlot80_UGen_WF_mul
-- name    : Formalism.MainNotions.UnusedSlot80.UGen.WF.mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:40:05.155628+00:00
-- url     : https://prove2.me/theorems/cf32468c-58e4-5f08-aebd-e0a07e998b79
-- title:
--   WF: mul
-- statement:
--   The WF construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvalZeroXEqUniformizer.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvalZeroXEqUniformizer.lean#L16-L21

import Definitions.hex_3e.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinLev
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_d5.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvalZeroXEqUniformizer
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.UGen.WF.mul {O : Type} [CommRing O] {p : O} {F F' : PowerSeries O} {N N' : ℕ} (h1 : WF p F N)
    (h2 : WF p F' N') : WF p (F * F') (N + N') := by sorry
