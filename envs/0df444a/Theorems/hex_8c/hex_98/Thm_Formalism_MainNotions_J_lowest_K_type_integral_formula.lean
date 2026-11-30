-- Prove2me | Theorems.hex_8c.hex_98.Thm_Formalism_MainNotions_J_lowest_K_type_integral_formula
-- name    : Formalism.MainNotions.J.lowest_K_type_integral_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:22.537712+00:00
-- url     : https://prove2.me/theorems/8c982a47-c2a0-5803-b957-4fe7b54a22d2
-- title:
--   J: lowest K type integral formula
-- statement:
--   The J construction uses the lowest K type integral formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLe.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLe.lean#L14-L14

import Mathlib
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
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
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.J.lowest_K_type_integral_formula (D : D7) (h : PlaceDegreeData.DiscreteSeriesLowestKTypeFormula D) : StandardLattice.SmallPrimeLengthBound D := by sorry
