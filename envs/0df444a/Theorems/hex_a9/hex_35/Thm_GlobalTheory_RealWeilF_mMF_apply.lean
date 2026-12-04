-- Prove2me | Theorems.hex_a9.hex_35.Thm_GlobalTheory_RealWeilF_mMF_apply
-- name    : GlobalTheory.RealWeilF.mMF_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:59:09.056362+00:00
-- url     : https://prove2.me/theorems/a9352378-c4e6-53c7-9c60-5c2769240a45
-- title:
--   Real Weil F: m MF apply
-- statement:
--   The Real Weil F construction uses the m MF apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L213-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L213-L215

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix
open GlobalTheory GlobalTheory.RealWeilF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
  (ψ : AddChar (AF F) ℂ)
open Classical

theorem GlobalTheory.RealWeilF.mMF_apply (θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)) (g : GAF σ JS) (h : GAF σ JT) :
    mMF σ JS JT θ (g, h) =
      GlobalTheory.RealWeil.blk (fun w => compAtF θ w (mtF σ JT h)) fun w => compAtF θ w (mtF σ JS g⁻¹) := by sorry
