-- Prove2me | Theorems.hex_c5.hex_f6.Thm_GlobalTheory_Per_ThetaAut_isThetaFun_jacOp
-- name    : GlobalTheory.Per.ThetaAut.isThetaFun_jacOp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:03:48.680974+00:00
-- url     : https://prove2.me/theorems/c5f62d2a-9af9-57eb-a717-e538b38e51c7
-- title:
--   Theta Aut: is Theta Fun jac Op
-- statement:
--   The Theta Aut construction uses the is Theta Fun jac Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaKernelInvariance.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaKernelInvariance.lean#L42-L49

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugationStatement
import Definitions.hex_11.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycleStatement
import Definitions.hex_64.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.ThetaAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}

theorem GlobalTheory.Per.ThetaAut.isThetaFun_jacOp (Wl : WeilTied D X T) {L A : HSp D} (hne : L.rank ≠ A.rank) (c : D.host.E)
    (a : Fin A.rank → AE D) (t : AE D) (Φ : X.Sch L A) :
    IsThetaFun Wl.ψ L A (jacOp Wl.ψ L A c a t (Wl.evS L A Φ)) := by sorry
