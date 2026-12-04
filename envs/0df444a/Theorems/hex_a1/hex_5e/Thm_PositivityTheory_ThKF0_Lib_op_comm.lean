-- Prove2me | Theorems.hex_a1.hex_5e.Thm_PositivityTheory_ThKF0_Lib_op_comm
-- name    : PositivityTheory.ThKF0.Lib.op_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:26.386576+00:00
-- url     : https://prove2.me/theorems/a15ed8ab-235e-5ba5-be46-c1d286762cfa
-- title:
--   Lib: op comm
-- statement:
--   The Lib construction uses the op comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/NormIteratedFDerivIdLeOneAdd.lean#L314-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/NormIteratedFDerivIdLeOneAdd.lean#L314-L326

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_d0.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExpAlt
import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped TensorProduct SchwartzMap LineDeriv ComplexConjugate
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Lib
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.ThKF0.Lib.op_comm (a a' : V) (L L' : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) (x : V) :
    op a L (op a' L' f) x - op a' L' (op a L f) x =
      (-(2 * Real.pi * Complex.I)) * (((L' a - L a' : ℝ) : ℂ) * f x) := by sorry
