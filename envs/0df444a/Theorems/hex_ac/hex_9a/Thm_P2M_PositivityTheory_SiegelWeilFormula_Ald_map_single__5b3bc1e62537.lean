-- Prove2me | Theorems.hex_ac.hex_9a.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_map_single__5b3bc1e62537
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_map_single__5b3bc1e62537
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:58:22.646461+00:00
-- url     : https://prove2.me/theorems/ac9a3132-08a1-5643-b243-169f11d96f2f
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald map single  5b3bc1e62537: P2 M Positivity Theory Siegel Weil Formula Ald map single  5b3bc1e62537
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald map single  5b3bc1e62537 construction uses the P2 M Positivity Theory Siegel Weil Formula Ald map single  5b3bc1e62537 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartB.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartB.lean#L19-L23

import Definitions.hex_ad.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartA
import Definitions.hex_f0.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_map_single__5b3bc1e62537 {m k : ℕ} (a : Fin m) (c : Fin k) (z : AE F E) :
    (Matrix.single a c z).map (cA σ) = Matrix.single a c (cA σ z) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«map_single'» := P2M_PositivityTheory_SiegelWeilFormula_Ald_map_single__5b3bc1e62537
