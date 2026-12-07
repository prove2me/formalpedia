-- Prove2me | Theorems.hex_59.hex_9a.Thm_PositivityTheory_SiegelWeilFormula_Tunit_trace_gram
-- name    : PositivityTheory.SiegelWeilFormula.Tunit.trace_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:44:59.604011+00:00
-- url     : https://prove2.me/theorems/599a0172-44e2-5397-96d4-2fddb26a12d3
-- title:
--   Tunit: trace gram
-- statement:
--   The Tunit construction uses the trace gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DarbouxCharts/DarbouxAnti.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DarbouxCharts/DarbouxAnti.lean#L44-L51

import Definitions.hex_91.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_THeis
import Definitions.hex_60.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaParabolic_TThetaSum
import Definitions.hex_34.hex_4e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_DarbouxAnti
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tunit
open PositivityTheory.SiegelWeilFormula.Tpar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Tunit.trace_gram {m n : ℕ} (Z X : Matrix (Fin m) (Fin n) (AE F E)) (J : Matrix (Fin m) (Fin m) (AE F E)) :
    Matrix.trace (Zᵀ * J * X.map (cA σ)) = Matrix.trace (Z * (X.map (cA σ))ᵀ * Jᵀ) := by sorry
