-- Prove2me | Theorems.hex_c5.hex_42.Thm_GlobalTheory_T_config_b_unipotent_evaluation
-- name    : GlobalTheory.T.config_b_unipotent_evaluation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:06:37.204552+00:00
-- url     : https://prove2.me/theorems/c542337d-2a06-5088-a8c0-e8a2a9ccf915
-- title:
--   T: config b unipotent evaluation
-- statement:
--   The T construction uses the config b unipotent evaluation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBUnipotentEvaluationStatement.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBUnipotentEvaluationStatement.lean#L9-L14

import Mathlib
import Definitions.hex_bc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBUnipotentEvaluation
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBUnipotentEvaluationStatement
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_b_unipotent_evaluation : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ u ∈ unip σ G.V' H, ∀ Φ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))), e' (om' (u, 1) Φ) = e' Φ := by sorry
