-- Prove2me | Theorems.hex_b3.hex_6b.Thm_PositivityTheory_SiegelWeilFormula_Tunit_symp_cols
-- name    : PositivityTheory.SiegelWeilFormula.Tunit.symp_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:44:32.867788+00:00
-- url     : https://prove2.me/theorems/b36b75a5-cc06-5136-ab54-d134ff047a1e
-- title:
--   Tunit: symp cols
-- statement:
--   The Tunit construction uses the symp cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DarbouxCharts/DarbouxAnti.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DarbouxCharts/DarbouxAnti.lean#L35-L42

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

theorem PositivityTheory.SiegelWeilFormula.Tunit.symp_cols {m n : ℕ} (Z X : Matrix (Fin m) (Fin n) (AE F E)) (P Q : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E))
    (JA : Matrix (Fin m) (Fin m) (AE F E)) (JB : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) :
    symp (R := AF F) (cA σ) (-1) JA JB (Z * Pᵀ) (X * Qᵀ) =
      Algebra.trace (AF F) (AE F E) (-(Matrix.trace (Z * (Pᵀ * JB * Q.map (cA σ)) * (X.map (cA σ))ᵀ * JAᵀ))) := by sorry
