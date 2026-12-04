-- Prove2me | Theorems.hex_cc.hex_29.Thm_GlobalTheory_LeviOp_mulVec_mem
-- name    : GlobalTheory.LeviOp.mulVec_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:43:43.657974+00:00
-- url     : https://prove2.me/theorems/cc2929ec-03a6-54c5-a545-f0460a98be54
-- title:
--   Levi Op: mul Vec mem
-- statement:
--   The Levi Op construction uses the mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForLeviMatrix.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForLeviMatrix.lean#L78-L83

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_66.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForLeviMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LeviOp
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [NumberField F]

theorem GlobalTheory.LeviOp.mulVec_mem {v : Pl F} (M : Matrix κ κ F)
    (hM : ∀ i j, algebraMap F (Fv F v) (M i j) ∈ v.adicCompletionIntegers F) (x : κ → Fv F v)
    (hx : ∀ i, x i ∈ v.adicCompletionIntegers F) (i : κ) :
    (M.map (algebraMap F (Fv F v)) *ᵥ x) i ∈ v.adicCompletionIntegers F := by sorry
