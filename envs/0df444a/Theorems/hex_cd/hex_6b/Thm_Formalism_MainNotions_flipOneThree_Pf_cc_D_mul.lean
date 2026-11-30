-- Prove2me | Theorems.hex_cd.hex_6b.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_D_mul
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_D_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:43.451033+00:00
-- url     : https://prove2.me/theorems/cd6b526d-16cf-5a6f-b30b-77edd2c2d1f4
-- title:
--   Pf: cc D mul
-- statement:
--   The Pf construction uses the cc D mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L213-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L213-L220

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.flipOneThree.Pf.cc_D_mul {K : Type*} [Field K] (k : ℕ) (c : K) : lb_D k 1 c * lb_D k 1 c = lb_D k 1 (c * c) := by sorry
