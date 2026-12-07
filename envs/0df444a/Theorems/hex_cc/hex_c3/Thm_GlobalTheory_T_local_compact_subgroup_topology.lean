-- Prove2me | Theorems.hex_cc.hex_c3.Thm_GlobalTheory_T_local_compact_subgroup_topology
-- name    : GlobalTheory.T.local_compact_subgroup_topology
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:20:46.70271+00:00
-- url     : https://prove2.me/theorems/ccc3be22-7baa-54e5-ac46-866c8011478a
-- title:
--   T: local compact subgroup topology
-- statement:
--   The T construction uses the local compact subgroup topology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCompactSubgroupTopologyStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCompactSubgroupTopologyStatement.lean#L12-L17

import Mathlib
import Definitions.hex_54.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactSubgroupTopology
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_8b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactSubgroupTopologyStatement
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

theorem GlobalTheory.T.local_compact_subgroup_topology : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F),
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    CompactSpace (KAt K (evFin F v)) ∧ SecondCountableTopology (KAt K (evFin F v)) ∧ T2Space (KAt K (evFin F v)) := by sorry
