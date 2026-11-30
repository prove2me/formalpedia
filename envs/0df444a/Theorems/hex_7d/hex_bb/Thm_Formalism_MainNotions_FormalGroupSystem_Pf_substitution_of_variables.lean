-- Prove2me | Theorems.hex_7d.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_substitution_of_variables
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.substitution_of_variables
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:32:24.204745+00:00
-- url     : https://prove2.me/theorems/7dbb9f74-acb7-4103-b277-102c6b1ea2b6
-- title:
--   Pf: substitution of variables
-- statement:
--   The Pf construction uses the substitution of variables property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean#L189-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean#L189-L194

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.substitution_of_variables {σ : Type} (be : MvPowerSeries (Fin 2) (K0 p)) (a b : σ) :
    sub2 p be (MvPowerSeries.X a) (MvPowerSeries.X b) = ren ![a, b] be := by sorry
