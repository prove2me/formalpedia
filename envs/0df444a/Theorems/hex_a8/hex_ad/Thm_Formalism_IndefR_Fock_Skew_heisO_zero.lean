-- Prove2me | Theorems.hex_a8.hex_ad.Thm_Formalism_IndefR_Fock_Skew_heisO_zero
-- name    : Formalism.IndefR.Fock.Skew.heisO_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:18.666408+00:00
-- url     : https://prove2.me/theorems/a8ad13e8-2d36-58bc-822b-eab102f2e6c0
-- title:
--   Skew: heis O zero
-- statement:
--   The Skew construction uses the heis O zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L78-L81

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.Skew.heisO_zero (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} (f : WO S T → ℂ) (w : WO S T) :
    heisO ψ S T 0 f w = f w := by sorry
