-- Prove2me | Theorems.hex_c0.hex_aa.Thm_GlobalTheory_ConeSoB_intOK_lin
-- name    : GlobalTheory.ConeSoB.intOK_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:19:33.100035+00:00
-- url     : https://prove2.me/theorems/c0aa3409-d91d-507f-86d1-ac50aa1552fe
-- title:
--   Cone So B: int OK lin
-- statement:
--   The Cone So B construction uses the int OK lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeIntZero.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeIntZero.lean#L52-L68

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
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
open GlobalTheory GlobalTheory.ConeSoB
open MeasureTheory Filter
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}
variable (B : Base F E) (M : Model σ X W) (om : Rep σ X W) (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) (K : Subgroup (UA σ X.J))
  (μK : Measure K) (μ : Measure (AE F E)ˣ) (u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)) (ν : Chr F E) (z : ℕ)
variable {B M om e K μK μ u ν z}

theorem GlobalTheory.ConeSoB.intOK_lin (a b : ℂ) {Φ Ψ : Fn F n d} (hΦ : IntOK B M om e K μK μ u ν z Φ) (hΨ : IntOK B M om e K μK μ u ν z Ψ) :
    IntOK B M om e K μK μ u ν z (a • Φ + b • Ψ) ∧
      cone B M om e K μK μ u ν z (a • Φ + b • Ψ) = a • cone B M om e K μK μ u ν z Φ + b • cone B M om e K μK μ u ν z Ψ := by sorry
