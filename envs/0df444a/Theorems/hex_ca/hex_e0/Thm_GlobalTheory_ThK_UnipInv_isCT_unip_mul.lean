-- Prove2me | Theorems.hex_ca.hex_e0.Thm_GlobalTheory_ThK_UnipInv_isCT_unip_mul
-- name    : GlobalTheory.ThK.UnipInv.isCT_unip_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:07:46.26152+00:00
-- url     : https://prove2.me/theorems/cae0f0c8-10a9-5512-a41e-98606e6d39d1
-- title:
--   Unip Inv: is CT unip mul
-- statement:
--   The Unip Inv construction uses the is CT unip mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLeftUnipotentInvariant.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLeftUnipotentInvariant.lean#L71-L78

import Mathlib
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
import Definitions.hex_79.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermLeftUnipotentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.RealK GlobalTheory.ThK.StepK
open MeasureTheory
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipInv

theorem GlobalTheory.ThK.UnipInv.isCT_unip_mul : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n₁ : ℕ} {Y : Spc F E n} {H : Plane E n n₁}, (∃ (μ : Measure (unip σ Y H)) (𝓕 : Set (unip σ Y H)), μ.IsHaarMeasure ∧ IsFundamentalDomain ((ratU σ Y.J).subgroupOf (unip σ Y H)) 𝓕 μ ∧ μ 𝓕 = 1) →
    ∀ {f c : UA σ Y.J → ℂ}, IsCT (W := Y) H f c → ∀ u ∈ unip σ Y H, ∀ h, c (u * h) = c h := by sorry
