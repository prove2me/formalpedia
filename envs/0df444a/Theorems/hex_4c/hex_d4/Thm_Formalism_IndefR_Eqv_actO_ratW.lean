-- Prove2me | Theorems.hex_4c.hex_d4.Thm_Formalism_IndefR_Eqv_actO_ratW
-- name    : Formalism.IndefR.Eqv.actO_ratW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:48:55.944485+00:00
-- url     : https://prove2.me/theorems/4cd456c6-53fd-5207-a710-57a370c02f0f
-- title:
--   Eqv: act O rat W
-- statement:
--   The Eqv construction uses the act O rat W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L95-L102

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

theorem Formalism.IndefR.Eqv.actO_ratW (S T : HSp D) {γ : GA D S} {γ' : GA D T} (hγ : γ ∈ GQ S) (hγ' : γ' ∈ GQ T)
    (ξ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    ∃ ξ' : Matrix (Fin T.rank) (Fin S.rank) D.host.E, actO S T γ γ' (ratW T S ξ) = ratW T S ξ' := by sorry
