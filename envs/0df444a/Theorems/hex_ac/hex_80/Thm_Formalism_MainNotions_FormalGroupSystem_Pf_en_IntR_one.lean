-- Prove2me | Theorems.hex_ac.hex_80.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_one
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.en_IntR_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:26:05.360065+00:00
-- url     : https://prove2.me/theorems/ac80392d-040e-5b1f-b2d7-1d3ae6029da7
-- title:
--   Pf: en Int R one
-- statement:
--   The Pf construction uses the en Int R one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelProductForm.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelProductForm.lean#L22-L28

import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_85.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm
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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {ι K : Type} [Field K] {R : Subring K}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.en_IntR_one : IntR R (1 : MvPowerSeries ι K) := by sorry
