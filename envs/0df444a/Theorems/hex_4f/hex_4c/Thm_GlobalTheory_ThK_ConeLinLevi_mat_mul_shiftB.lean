-- Prove2me | Theorems.hex_4f.hex_4c.Thm_GlobalTheory_ThK_ConeLinLevi_mat_mul_shiftB
-- name    : GlobalTheory.ThK.ConeLinLevi.mat_mul_shiftB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:03:22.417891+00:00
-- url     : https://prove2.me/theorems/4f4c6d75-7cbf-5df3-b462-cb46b526de4b
-- title:
--   Cone Lin Levi: mat mul shift B
-- statement:
--   The Cone Lin Levi construction uses the mat mul shift B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleLocalPartCaseBFourth.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleLocalPartCaseBFourth.lean#L48-L53

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarMemIdelesAtOfIsLevi
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriple
import Definitions.hex_ae.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvLocOpComm
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_59.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBFourth
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeLinLevi

theorem GlobalTheory.ThK.ConeLinLevi.mat_mul_shiftB {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d n₁ d₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {H : Plane E n n₁} (H' : Plane E d d₁)
    {t : (AE F E)ˣ} {g₀ : UA σ X₁.J} {m : UA σ X.J} (hm : IsLevi (W₁ := X₁) H t g₀ m) (s : (AE F E)ˣ) :
    mat m * shiftB σ H H' (t * s) = shiftB σ H H' s := by sorry
