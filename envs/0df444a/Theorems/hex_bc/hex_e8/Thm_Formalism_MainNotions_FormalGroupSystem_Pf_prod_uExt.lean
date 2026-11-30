-- Prove2me | Theorems.hex_bc.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_prod_uExt
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.prod_uExt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:04.150181+00:00
-- url     : https://prove2.me/theorems/bce865e6-9442-43d8-8f22-ec7f94e26a1a
-- title:
--   Pf: prod u Ext
-- statement:
--   The Pf construction uses the prod u Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L151-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L151-L153

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.prod_uExt (u : ℕ → X.G.Kf) {j : ℕ} (hj : j ≤ X.mm) :
    ∏ a ∈ Icc 1 j, uExt X u a = ∏ a ∈ Icc 1 j, u a := by sorry
