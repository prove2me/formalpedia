-- Prove2me | Theorems.hex_cc.hex_61.Thm_GlobalTheory_ThK_DescB_CuspDiff_levi_mul_inv_mem_unip
-- name    : GlobalTheory.ThK.DescB.CuspDiff.levi_mul_inv_mem_unip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:25:12.058751+00:00
-- url     : https://prove2.me/theorems/cc610182-29fd-548c-a99d-3a1bf1dc0d22
-- title:
--   Cusp Diff: levi mul inv mem unip
-- statement:
--   The Cusp Diff construction uses the levi mul inv mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDataOfMemDiffs.lean#L19-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDataOfMemDiffs.lean#L19-L39

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_7d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftNonvanishing
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetSmoothModerateGrowth
import Definitions.hex_6c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedInvariance
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_1d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtMulLeftUnip
import Definitions.hex_fa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLeviStatement
import Definitions.hex_97.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExistsStatement
import Definitions.hex_e5.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSmallUnitaryStatement
import Definitions.hex_05.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedGrowthStatement
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDataOfMemDiffs
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.CuspDiff

theorem GlobalTheory.ThK.DescB.CuspDiff.levi_mul_inv_mem_unip {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {h₁ : UA σ W₁.J} {m m' : UA σ W.J}
    (hm : IsLevi (W₁ := W₁) H' 1 h₁ m) (hm' : IsLevi (W₁ := W₁) H' 1 h₁ m') : m * m'⁻¹ ∈ unip σ W H' := by sorry
