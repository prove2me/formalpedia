-- Prove2me | Theorems.hex_96.hex_19.Thm_GlobalTheory_GLFin_mem_typeOf
-- name    : GlobalTheory.GLFin.mem_typeOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:24.55107+00:00
-- url     : https://prove2.me/theorems/9619380c-f7fa-58a2-ac91-1d649c267eca
-- title:
--   GLFin: mem type Of
-- statement:
--   The GLFin construction uses the mem type Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemL2OfSmoothVector.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemL2OfSmoothVector.lean#L21-L23

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.GLFin
variable {Γ K : Type*} [Group Γ] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem GlobalTheory.GLFin.mem_typeOf {σ : Γ →* (K →L[ℂ] K)} {v w : K} :
    w ∈ typeOf σ v ↔ ∀ c : Γ →₀ ℂ, (∀ γ, algOp σ c (σ γ v) = 0) → algOp σ c w = 0 := by sorry
