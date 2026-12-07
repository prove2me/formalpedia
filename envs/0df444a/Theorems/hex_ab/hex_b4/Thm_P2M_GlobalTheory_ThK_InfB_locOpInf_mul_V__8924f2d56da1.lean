-- Prove2me | Theorems.hex_ab.hex_b4.Thm_P2M_GlobalTheory_ThK_InfB_locOpInf_mul_V__8924f2d56da1
-- name    : P2M_GlobalTheory_ThK_InfB_locOpInf_mul_V__8924f2d56da1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:34.228618+00:00
-- url     : https://prove2.me/theorems/abb428b4-2c76-565d-851e-07e01d8a3ae7
-- title:
--   P2 M Global Theory Th K Inf B loc Op Inf mul V  8924f2d56da1: P2 M Global Theory Th K Inf B loc Op Inf mul V  8924f2d56da1
-- statement:
--   The P2 M Global Theory Th K Inf B loc Op Inf mul V  8924f2d56da1 construction uses the P2 M Global Theory Th K Inf B loc Op Inf mul V  8924f2d56da1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorMul.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorMul.lean#L11-L20

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_2c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMul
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfB

theorem P2M_GlobalTheory_ThK_InfB_locOpInf_mul_V__8924f2d56da1 : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ p ∈ UAt σ G.V' (evI F), ∀ g ∈ UAt σ G.V' (evI F), ∀ f : SInf F (Fin a' × Fin (a + a')),
      locOpInf (om' (p * g, 1)) f = locOpInf (om' (p, 1)) (locOpInf (om' (g, 1)) f) := by sorry

alias «GlobalTheory».«ThK».«InfB».«locOpInf_mul_V'» := P2M_GlobalTheory_ThK_InfB_locOpInf_mul_V__8924f2d56da1
