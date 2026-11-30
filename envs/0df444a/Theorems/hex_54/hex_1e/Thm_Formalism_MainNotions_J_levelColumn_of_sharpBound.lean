-- Prove2me | Theorems.hex_54.hex_1e.Thm_Formalism_MainNotions_J_levelColumn_of_sharpBound
-- name    : Formalism.MainNotions.J.levelColumn_of_sharpBound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:35:27.578803+00:00
-- url     : https://prove2.me/theorems/541ec631-568f-571d-b604-7c7b3aa33225
-- title:
--   J: level Column of sharp Bound
-- statement:
--   The J construction uses the level Column of sharp Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLl.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLl.lean#L19-L21

import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.levelColumn_of_sharpBound {Dx : DivX D} {T : TwForms D} (h5 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp D u) (hTw : LevelPrimeColumnOtherTuples D Dx T) :
    ValuationAtLevelPrime D Dx T := by sorry
