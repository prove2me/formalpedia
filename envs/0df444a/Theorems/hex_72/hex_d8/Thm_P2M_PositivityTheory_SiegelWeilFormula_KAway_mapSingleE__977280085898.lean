-- Prove2me | Theorems.hex_72.hex_d8.Thm_P2M_PositivityTheory_SiegelWeilFormula_KAway_mapSingleE__977280085898
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KAway_mapSingleE__977280085898
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:04:30.818487+00:00
-- url     : https://prove2.me/theorems/72d8dfd7-cd91-5955-abed-ad1cb4712e3c
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KAway map Single E  977280085898: P2 M Positivity Theory Siegel Weil Formula KAway map Single E  977280085898
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KAway map Single E  977280085898 construction uses the P2 M Positivity Theory Siegel Weil Formula KAway map Single E  977280085898 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/SumIdemMul.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/SumIdemMul.lean#L19-L23

import Definitions.hex_68.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SigmaSigma
import Definitions.hex_06.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_DecAlg
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalIdempotentsAdeleUnitCombination
import Definitions.hex_91.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SumIdemMul
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KAway_mapSingleE__977280085898 {Ω G : Type} [Field Ω] [FunLike G E Ω] [RingHomClass G E Ω] (f : G) {n : ℕ} (p q : Fin n) :
    (Matrix.single p q (1 : E)).map f = Matrix.single p q 1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KAway».«mapSingleE₀» := P2M_PositivityTheory_SiegelWeilFormula_KAway_mapSingleE__977280085898
