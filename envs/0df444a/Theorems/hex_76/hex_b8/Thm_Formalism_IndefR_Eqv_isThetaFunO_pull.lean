-- Prove2me | Theorems.hex_76.hex_b8.Thm_Formalism_IndefR_Eqv_isThetaFunO_pull
-- name    : Formalism.IndefR.Eqv.isThetaFunO_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:15:45.237518+00:00
-- url     : https://prove2.me/theorems/76b8a1f6-537b-5bdc-a879-6b5e27f4561b
-- title:
--   Eqv: is Theta Fun O pull
-- statement:
--   The Eqv construction uses the is Theta Fun O pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L114-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L114-L141

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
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
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.isThetaFunO_pull (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {γ : GA D S} {γ' : GA D T}
    (hγ : γ ∈ GQ S) (hγ' : γ' ∈ GQ T) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    IsThetaFunO ψ S T (pull S T γ γ' f) := by sorry
