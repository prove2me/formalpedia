-- Prove2me | Theorems.hex_d1.hex_2f.Thm_GlobalTheory_JacquetLine_jacKer_le_ker
-- name    : GlobalTheory.JacquetLine.jacKer_le_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:41:37.902276+00:00
-- url     : https://prove2.me/theorems/d12f0297-385a-539f-a0b3-7b93b1c6966d
-- title:
--   Jacquet Line: jac Ker le ker
-- statement:
--   The Jacquet Line construction uses the jac Ker le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipAugLeJacKer.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipAugLeJacKer.lean#L28-L36

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JacquetLine
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.JacquetLine.jacKer_le_ker (om : Rep σ X W) (H' : Plane E d d₁) (v : Pl F)
    (ℓ : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] ℂ) (h₁ : augAt om v ≤ LinearMap.ker ℓ)
    (h₂ : ∀ u ∈ unip σ W H', u ∈ UAt σ W (evFin F v) → ∀ φ₀ ∈ SB (Fin n × Fin d → Fv F v),
      ∀ φ₁ ∈ SB (Fin n × Fin d → Fv F v), Acts (evFin F v) (om (1, u)) φ₀ φ₁ → ℓ φ₁ = ℓ φ₀) :
    jacKer om H' v ≤ LinearMap.ker ℓ := by sorry
