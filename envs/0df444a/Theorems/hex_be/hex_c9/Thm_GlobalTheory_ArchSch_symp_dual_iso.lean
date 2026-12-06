-- Prove2me | Theorems.hex_be.hex_c9.Thm_GlobalTheory_ArchSch_symp_dual_iso
-- name    : GlobalTheory.ArchSch.symp_dual_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:40:03.433687+00:00
-- url     : https://prove2.me/theorems/bec950aa-d25d-5e58-867b-f16177aee25f
-- title:
--   Arch Sch: symp dual iso
-- statement:
--   The Arch Sch construction uses the symp dual iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormSwapOfSkew.lean#L22-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormSwapOfSkew.lean#L22-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_1b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormSwapOfSkew
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.ArchSch

theorem GlobalTheory.ArchSch.symp_dual_iso : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {n d d₁ : ℕ} (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r' s' i₀ i₁ : ℕ)
    (JX : Matrix (Fin n) (Fin n) E),
    W.IsSkew σ B r' s' → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ (_hB : B.IsGood σ := by assumption) (b c : Fin n → AE F E),
    symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F W.J) (Matrix.vecMulVec b (incV F H'.y))
      (Matrix.vecMulVec c (incV F H'.x)) =
    Algebra.trace (AF F) (AE F E) (b ⬝ᵥ (incM F JX *ᵥ fun k => cA σ (c k))) := by sorry
