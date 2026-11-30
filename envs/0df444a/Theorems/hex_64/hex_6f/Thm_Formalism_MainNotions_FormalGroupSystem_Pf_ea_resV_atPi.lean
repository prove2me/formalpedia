-- Prove2me | Theorems.hex_64.hex_6f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_resV_atPi
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_resV_atPi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:39:57.510325+00:00
-- url     : https://prove2.me/theorems/646fea42-3f13-533d-a736-00fe93af16e4
-- title:
--   Pf: ea res V at Pi
-- statement:
--   The Pf construction uses the ea res V at Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaDegreeMapDomain.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaDegreeMapDomain.lean#L84-L87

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
omit hf

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_resV_atPi (vp : R) (a : MvPowerSeries ι R) : resV f (atPi vp a) = atPi vp (resV f a) := by sorry
