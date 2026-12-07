-- Prove2me | Theorems.hex_a9.hex_3c.Thm_GlobalTheory_SchrLocConst_shiftB_locOp_locallyConstant
-- name    : GlobalTheory.SchrLocConst.shiftB_locOp_locallyConstant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:45.722509+00:00
-- url     : https://prove2.me/theorems/a93c3fa6-aa19-586c-973b-6b7e2edc5d28
-- title:
--   Schr Loc Const: shift B loc Op locally Constant
-- statement:
--   The Schr Loc Const construction uses the shift B loc Op locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorIdeleConstant.lean#L83-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorIdeleConstant.lean#L83-L95

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstant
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.SchrLocConst
open scoped GlobalTheory.VacAny

theorem GlobalTheory.SchrLocConst.shiftB_locOp_locallyConstant : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (H : Plane E n n₁)
    (H' : Plane E d d₁), Continuous B.ψ → ∀ (v : Pl F), ∀ ψ ∈ SB (Fin n × Fin d → Fv F v),
    ∃ g : (Fv F v ⊗[F] E) → (Fin n × Fin d → Fv F v) → ℂ, IsLocallyConstant g ∧
      ∀ l ∈ idelesAt E (evFin F v), locOp v (M.co.rho B.ψ (partFin v (shiftB σ H H' l))) ψ =
        g ((GlobalTheory.Doubling.unitFin F E v l : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) := by sorry
