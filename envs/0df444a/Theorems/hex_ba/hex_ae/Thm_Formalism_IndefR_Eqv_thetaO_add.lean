-- Prove2me | Theorems.hex_ba.hex_ae.Thm_Formalism_IndefR_Eqv_thetaO_add
-- name    : Formalism.IndefR.Eqv.thetaO_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:44:33.776762+00:00
-- url     : https://prove2.me/theorems/baae6c1b-4241-55fc-85bd-0a84183026e2
-- title:
--   Eqv: theta O add
-- statement:
--   The Eqv construction uses the theta O add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IpTheta.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IpTheta.lean#L20-L41

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem Formalism.IndefR.Eqv.thetaO_add {f g : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (hg : IsThetaFunO ψ S T g) :
    IsThetaFunO ψ S T (f + g) := by sorry
