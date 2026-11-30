-- Prove2me | Theorems.hex_9c.hex_52.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_sub
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_inParam_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:04:38.479501+00:00
-- url     : https://prove2.me/theorems/9c52d253-d1b9-56b2-94ee-6f9440119aef
-- title:
--   Pf: th in Param sub
-- statement:
--   The Pf construction uses the th in Param sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean#L139-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean#L139-L143

import Definitions.hex_c6.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpRename
import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_inParam_sub {σ : Type} [Finite σ] (f g : MvPowerSeries σ (K0 p)) :
    inParam p (f - g) = inParam p f - inParam p g := by sorry
