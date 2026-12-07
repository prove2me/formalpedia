-- Prove2me | Theorems.hex_a6.hex_f4.Thm_UpperTheory_unipotent_schwartz_locally_constant
-- name    : UpperTheory.unipotent_schwartz_locally_constant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:17.39824+00:00
-- url     : https://prove2.me/theorems/a6f499fe-fde7-58a2-ba4c-7cfae622976a
-- title:
--   Upper Theory: unipotent schwartz locally constant
-- statement:
--   The Upper Theory construction uses the unipotent schwartz locally constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentSchwartzLocallyConstant.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentSchwartzLocallyConstant.lean#L12-L33

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
import Definitions.hex_a2.hex_2a.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentSchwartzLocallyConstant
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny

theorem UpperTheory.unipotent_schwartz_locally_constant :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d n₁ d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W)
        (H : Plane E n n₁) (H' : Plane E d d₁), Continuous B.ψ → ∀ (v : Pl F), ∀ φ ∈ SB (Fin n × Fin d → Fv F v),
        IsLocallyConstant fun s : Fv F v ⊗[F] E => locOp v (M.co.rho B.ψ (partFin v (uS σ H H' v s))) φ := by sorry
