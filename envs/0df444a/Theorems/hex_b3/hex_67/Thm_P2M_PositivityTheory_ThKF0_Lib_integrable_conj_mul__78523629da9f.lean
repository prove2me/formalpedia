-- Prove2me | Theorems.hex_b3.hex_67.Thm_P2M_PositivityTheory_ThKF0_Lib_integrable_conj_mul__78523629da9f
-- name    : P2M_PositivityTheory_ThKF0_Lib_integrable_conj_mul__78523629da9f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:09:10.980859+00:00
-- url     : https://prove2.me/theorems/b367d128-09e1-542c-a489-e96cfa302c76
-- title:
--   P2 M Positivity Theory Th KF0 Lib integrable conj mul  78523629da9f: P2 M Positivity Theory Th KF0 Lib integrable conj mul  78523629da9f
-- statement:
--   The P2 M Positivity Theory Th KF0 Lib integrable conj mul  78523629da9f construction uses the P2 M Positivity Theory Th KF0 Lib integrable conj mul  78523629da9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/NormIteratedFDerivIdLeOneAdd.lean#L336-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/NormIteratedFDerivIdLeOneAdd.lean#L336-L337

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_d0.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExpAlt
import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (μ : Measure V) [μ.IsAddHaarMeasure]

theorem P2M_PositivityTheory_ThKF0_Lib_integrable_conj_mul__78523629da9f (p q : 𝓢(V, ℂ)) : Integrable (fun x => conj (p x) * q x) μ := by sorry

alias «PositivityTheory».«ThKF0».«Lib».«integrable_conj_mul₂» := P2M_PositivityTheory_ThKF0_Lib_integrable_conj_mul__78523629da9f
