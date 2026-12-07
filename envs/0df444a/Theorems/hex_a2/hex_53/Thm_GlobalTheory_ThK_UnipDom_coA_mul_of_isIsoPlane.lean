-- Prove2me | Theorems.hex_a2.hex_53.Thm_GlobalTheory_ThK_UnipDom_coA_mul_of_isIsoPlane
-- name    : GlobalTheory.ThK.UnipDom.coA_mul_of_isIsoPlane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:23.095475+00:00
-- url     : https://prove2.me/theorems/a253dc84-d63d-5f4c-926e-8e18b130a5ae
-- title:
--   Unip Dom: co A mul of is Iso Plane
-- statement:
--   The Unip Dom construction uses the co A mul of is Iso Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordAdditive.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordAdditive.lean#L12-L27

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_db.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordAdditive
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.UnipDom.Additive

theorem GlobalTheory.ThK.UnipDom.coA_mul_of_isIsoPlane : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁), IsCMExt F E σ → (∀ i j, σ (Y.J j i) = -Y.J i j) → IsIsoPlane σ B H Y Y₁ → ∀ u ∈ unip σ Y H, ∀ v ∈ unip σ Y H, coA σ Y.J H (u * v) = coA σ Y.J H u + coA σ Y.J H v := by sorry
