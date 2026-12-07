-- Prove2me | Theorems.hex_d8.hex_e7.Thm_GlobalTheory_ThK_LevNorm_conj_unip_mem
-- name    : GlobalTheory.ThK.LevNorm.conj_unip_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:51:36.80439+00:00
-- url     : https://prove2.me/theorems/d8e719a0-3634-572e-b114-a1bade3d81b5
-- title:
--   Lev Norm: conj unip mem
-- statement:
--   The Lev Norm construction uses the conj unip mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjUnipMem.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjUnipMem.lean#L10-L50

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjUnipMem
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LevNorm

theorem GlobalTheory.ThK.LevNorm.conj_unip_mem : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁),
    ∀ (t : (AE F E)ˣ) (a : UA σ X.J), IsLevi (W₁ := X₁) H t 1 a → ∀ n ∈ unip σ X H, a * n * a⁻¹ ∈ unip σ X H := by sorry
