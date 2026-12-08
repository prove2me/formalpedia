-- Prove2me | Theorems.hex_61.hex_71.Thm_P2M_PositivityTheory_SiegelWeilFormula_TW_Twp_trace_tmul__f8408f75519b
-- name    : P2M_PositivityTheory_SiegelWeilFormula_TW_Twp_trace_tmul__f8408f75519b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:49:41.963328+00:00
-- url     : https://prove2.me/theorems/6171da5e-8cd9-5b36-ab01-bc53ebd94b7b
-- title:
--   P2 M Positivity Theory Siegel Weil Formula TW Twp trace tmul  f8408f75519b: P2 M Positivity Theory Siegel Weil Formula TW Twp trace tmul  f8408f75519b
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula TW Twp trace tmul  f8408f75519b construction uses the P2 M Positivity Theory Siegel Weil Formula TW Twp trace tmul  f8408f75519b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WeylIntegralCovariance/RpSmulLeft.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WeylIntegralCovariance/RpSmulLeft.lean#L92-L97

import Definitions.hex_4e.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeylTheta_TWeylOf
import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Definitions.hex_b2.hex_10.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasND
import Definitions.hex_7d.hex_1b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeylIntegralCovariance_RpSmulLeft
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TW PositivityTheory.SiegelWeilFormula.TW.Twp
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem P2M_PositivityTheory_SiegelWeilFormula_TW_Twp_trace_tmul__f8408f75519b (R : Type) [CommRing R] [Algebra F R] [FiniteDimensional F E] (a : R) (e : E) :
    Algebra.trace R (R ⊗[F] E) (a ⊗ₜ[F] e) = a * algebraMap F R (Algebra.trace F E e) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«TW».«Twp».«trace_tmul'» := P2M_PositivityTheory_SiegelWeilFormula_TW_Twp_trace_tmul__f8408f75519b
