-- Prove2me | Theorems.hex_73.hex_60.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_resHom_apply
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_resHom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:39:43.076824+00:00
-- url     : https://prove2.me/theorems/73600d62-3e0e-5881-88be-80e2ce2f7aa6
-- title:
--   Pf: ea res Hom apply
-- statement:
--   The Pf construction uses the ea res Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaDegreeMapDomain.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaDegreeMapDomain.lean#L81-L81

import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
import Definitions.hex_ed.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaDegreeMapDomain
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
variable {ι κ R : Type} [CommRing R] (f : κ → ι)
variable {f} (hf : Function.Injective f)
include hf

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_resHom_apply (a : MvPowerSeries ι R) : ea_resHom hf a = resV f a := by sorry
