-- Prove2me | Theorems.hex_71.hex_03.Thm_Formalism_L2_G_Model_TS_formCoreSKX_of
-- name    : Formalism.L2.G.Model.TS.formCoreSKX_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:03.541461+00:00
-- url     : https://prove2.me/theorems/71039811-3720-58a4-bf80-12f9efeca124
-- title:
--   TS: form Core SKX of
-- statement:
--   The TS construction uses the form Core SKX of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FormCoreSKXOf.lean#L131-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FormCoreSKXOf.lean#L131-L150

import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_8c.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FormCoreSKXOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.INST

theorem Formalism.L2.G.Model.TS.formCoreSKX_of (h : FormCoreGX) : FormCoreSKX := by sorry
