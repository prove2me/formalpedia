-- Prove2me | Theorems.hex_82.hex_72.Thm_GlobalTheory_HeckeTh_mem_coset
-- name    : GlobalTheory.HeckeTh.mem_coset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:15:19.343696+00:00
-- url     : https://prove2.me/theorems/82726e90-a098-587f-a9b9-1d9188dcb47b
-- title:
--   Hecke Th: mem coset
-- statement:
--   The Hecke Th construction uses the mem coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOperatorHeckeTQEqUAddVTwist.lean#L152-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOperatorHeckeTQEqUAddVTwist.lean#L152-L167

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_42.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionUpperTriangularActionStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueModPrimePowDiamondIndepende
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_2e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctions
import Definitions.hex_20.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBActSgDDiamIff
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerClassEqImpPowRatioStatement
import Definitions.hex_b5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerRootOfInvariantTInvariantStatement
import Definitions.hex_a1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDerivQExpansionMulPrimePowCongrStatement
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOperatorHeckeTQEqUAddVTwist
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups Matrix
noncomputable section
open GlobalTheory GlobalTheory.HeckeTh
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open StabHecke

theorem GlobalTheory.HeckeTh.mem_coset {N l q : ℕ} (hq : q.Prime) {σ : SL(2, ℤ)} (hσ : IsDiam N l q σ) (hql : IsCoprime (q : ℤ) (l : ℤ))
    (m : Matrix (Fin 2) (Fin 2) ℤ) (hm : m.det = q) (hPm : PP N l m) :
    ∃ o', ∃ g : SL(2, ℤ), g ∈ Gam N l ∧ m = (g : Matrix (Fin 2) (Fin 2) ℤ) * repT q σ o' := by sorry
