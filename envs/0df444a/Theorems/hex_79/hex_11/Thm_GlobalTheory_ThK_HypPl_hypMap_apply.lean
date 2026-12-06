-- Prove2me | Theorems.hex_79.hex_11.Thm_GlobalTheory_ThK_HypPl_hypMap_apply
-- name    : GlobalTheory.ThK.HypPl.hypMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:39:49.366545+00:00
-- url     : https://prove2.me/theorems/7911f2d0-e805-5382-9162-707e77c10f55
-- title:
--   Hyp Pl: hyp Map apply
-- statement:
--   The Hyp Pl construction uses the hyp Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsHypPl.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsHypPl.lean#L86-L88

import Mathlib
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAutSub
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_bd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsHypPl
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.HypPl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}

theorem GlobalTheory.ThK.HypPl.hypMap_apply (H : Plane E n n₁) (p : E × (Fin n₁ → E) × E) :
    hypMap H p = p.1 • H.x + H.ι *ᵥ p.2.1 + p.2.2 • H.y := by sorry
