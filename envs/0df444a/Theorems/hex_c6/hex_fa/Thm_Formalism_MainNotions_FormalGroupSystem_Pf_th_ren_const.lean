-- Prove2me | Theorems.hex_c6.hex_fa.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_const
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_ren_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:11:32.784629+00:00
-- url     : https://prove2.me/theorems/c6fa8fc5-b5ff-4f7a-802b-0d857e1451c2
-- title:
--   Pf: th ren const
-- statement:
--   The Pf construction uses the th ren const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean#L167-L170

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_ren_const {κ σ R : Type} [Finite κ] [CommRing R] (φ : κ → σ) {f : MvPowerSeries κ R}
    (hf : MvPowerSeries.constantCoeff f = 0) : MvPowerSeries.constantCoeff (ren φ f) = 0 := by sorry
