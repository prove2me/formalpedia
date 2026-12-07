-- Prove2me | Theorems.hex_83.hex_70.Thm_PositivityTheory_FTA_ZFC_trace_map_cA
-- name    : PositivityTheory.FTA.ZFC.trace_map_cA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:32:02.655139+00:00
-- url     : https://prove2.me/theorems/8370c099-d5a5-50fa-8690-ce169a78ebb2
-- title:
--   ZFC: trace map c A
-- statement:
--   The ZFC construction uses the trace map c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/ArchimedeanJacquetFirstTerm/ArchimedeanWhittakerTrace/LZfcCore.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/ArchimedeanJacquetFirstTerm/ArchimedeanWhittakerTrace/LZfcCore.lean#L37-L38

import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_32.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacter
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_76.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ArchimedeanJacquetFirstTerm_ArchimedeanWhittakerTrace_LZfcCore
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.FTA PositivityTheory.FTA.ZFC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem PositivityTheory.FTA.ZFC.trace_map_cA (M : Matrix (Fin n) (Fin n) (AE F E)) : (M.map (cA σ)).trace = cA σ M.trace := by sorry
