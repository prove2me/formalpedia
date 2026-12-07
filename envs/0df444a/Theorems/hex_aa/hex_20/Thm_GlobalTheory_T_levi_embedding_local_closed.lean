-- Prove2me | Theorems.hex_aa.hex_20.Thm_GlobalTheory_T_levi_embedding_local_closed
-- name    : GlobalTheory.T.levi_embedding_local_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:46:12.31497+00:00
-- url     : https://prove2.me/theorems/aa204dd9-4283-51ed-a2fb-0cc71330e369
-- title:
--   T: levi embedding local closed
-- statement:
--   The T construction uses the levi embedding local closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalClosedStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalClosedStatement.lean#L12-L17

import Mathlib
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalClosed
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_26.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalClosedStatement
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
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_embedding_local_closed : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F),
    ∃ m₀ : idelesAt E (evFin F v) →* UAtSub σ G.V (evFin F v), Topology.IsClosedEmbedding m₀ ∧
      (∀ t, IsLevi H t.1 (1 : UA σ G₁.V.J) (m₀ t).1) ∧ ∀ t, m₀ t ∈ stabAt σ G.V (evFin F v) H.x → t = 1 := by sorry
