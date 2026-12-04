-- Prove2me | Theorems.hex_b8.hex_ce.Thm_GlobalTheory_AdaptedPlaneDual_form_gram
-- name    : GlobalTheory.AdaptedPlaneDual.form_gram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:12:24.267598+00:00
-- url     : https://prove2.me/theorems/b8ceacec-a093-57a1-8f96-a5606451c532
-- title:
--   Adapted Plane Dual: form gram
-- statement:
--   The Adapted Plane Dual construction uses the form gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementDualLattice.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementDualLattice.lean#L24-L29

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLattice
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.AdaptedPlaneDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdaptedPlaneDual.form_gram (σ : E →ₐ[F] E) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (ι : Matrix (Fin n) (Fin n₁) E)
    (y x : Fin n₁ → E) : form σ (ιᵀ * J * ι.map σ) y x = form σ J (ι *ᵥ y) (ι *ᵥ x) := by sorry
