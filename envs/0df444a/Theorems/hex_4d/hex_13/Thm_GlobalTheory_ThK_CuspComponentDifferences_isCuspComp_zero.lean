-- Prove2me | Theorems.hex_4d.hex_13.Thm_GlobalTheory_ThK_CuspComponentDifferences_isCuspComp_zero
-- name    : GlobalTheory.ThK.CuspComponentDifferences.isCuspComp_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:49:57.555456+00:00
-- url     : https://prove2.me/theorems/4d136168-319d-5a1b-960b-8650e3a440f8
-- title:
--   Cusp Component Differences: is Cusp Comp zero
-- statement:
--   The Cusp Component Differences construction uses the is Cusp Comp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedDiffsHermitianTwist.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedDiffsHermitianTwist.lean#L23-L26

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_89.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolDataPairStatement
import Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataWittFrameScaledStatement
import Definitions.hex_ca.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoWittFrameStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicLinearCombinationConstStatement
import Definitions.hex_b1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugateStatement
import Definitions.hex_66.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConjMaxCompactStatement
import Definitions.hex_a1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermLinearContinuousStatement
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDiffsHermitianTwist
import Theorems.hex_61.hex_bc.Thm_GlobalTheory_ThK_CuspCompV_isCuspComp_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspComponentDifferences
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.CuspComponentDifferences.isCuspComp_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
    {S : Finset (Fin r)} {K : Subgroup (GAd σ J)} : GlobalTheory.StdPar.IsCuspComp σ J X Y S K 0 0 := by sorry
