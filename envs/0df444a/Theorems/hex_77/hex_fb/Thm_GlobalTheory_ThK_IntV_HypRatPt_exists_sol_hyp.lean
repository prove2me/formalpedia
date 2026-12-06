-- Prove2me | Theorems.hex_77.hex_fb.Thm_GlobalTheory_ThK_IntV_HypRatPt_exists_sol_hyp
-- name    : GlobalTheory.ThK.IntV.HypRatPt.exists_sol_hyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:52:46.147739+00:00
-- url     : https://prove2.me/theorems/77fbeb29-d1ee-563c-8a6e-4e432c2a803d
-- title:
--   Hyp Rat Pt: exists sol hyp
-- statement:
--   The Hyp Rat Pt construction uses the exists sol hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalUnipotentCoordinate.lean#L20-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalUnipotentCoordinate.lean#L20-L60

import Mathlib
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAutSub
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_bd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsHypPl
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
import Definitions.hex_9e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalUnipotentCoordinate
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IntV GlobalTheory.ThK.IntV.HypRatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form

theorem GlobalTheory.ThK.IntV.HypRatPt.exists_sol_hyp {σ : E →ₐ[F] E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁}
    {H' : Plane E d d₁} (hσ : ∀ e, σ (σ e) = e) (hH : IsHypPl σ W W₁ H') (α : Fin d₁ → E) :
    ∃ t : Fin d → E, (∀ k, (H'.ι *ᵥ Pi.single k 1) ⬝ᵥ (W.J *ᵥ t) = α k) ∧ H'.x ⬝ᵥ (W.J *ᵥ t) = 0 := by sorry
