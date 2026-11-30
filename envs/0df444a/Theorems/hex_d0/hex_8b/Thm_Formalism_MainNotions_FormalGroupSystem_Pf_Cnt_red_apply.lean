-- Prove2me | Theorems.hex_d0.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_apply
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.red_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:52:14.4875+00:00
-- url     : https://prove2.me/theorems/d08b88da-2c2c-5cf2-b362-b54217b9b30d
-- title:
--   Cnt: red apply
-- statement:
--   The Cnt construction uses the red apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulMemLatOf.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulMemLatOf.lean#L14-L14

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.red_apply (w : Fin n → W) (i : Fin n) : red F n w i = algebraMap W F (w i) := by sorry
