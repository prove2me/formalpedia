-- Prove2me | Theorems.hex_7a.hex_39.Thm_GlobalTheory_InertiaLift_exists_congr
-- name    : GlobalTheory.InertiaLift.exists_congr
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:15:47.773141+00:00
-- url     : https://prove2.me/theorems/7a392ce3-f056-4193-9469-7d3958cc80e9
-- title:
--   Inertia Lift: exists congr
-- statement:
--   The Inertia Lift construction uses the exists congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteGaloisInertiaLiftsAbsoluteInertiaRat.lean#L67-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteGaloisInertiaLiftsAbsoluteInertiaRat.lean#L67-L103

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField Pointwise
open GlobalTheory GlobalTheory.InertiaLift
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem GlobalTheory.InertiaLift.exists_congr {A : ValuationSubring Ω} (s : Ω ≃+* Ω)
    (hs : ∀ y, A.valuation (s y) < 1 ↔ A.valuation y < 1)
    (h : ∀ x : 𝓞 F, A.valuation (s (algebraMap F Ω x) - algebraMap F Ω x) < 1) :
    ∃ g : Ω ≃ₐ[F] Ω, g ∈ Dec (F := F) A ∧
      ∀ b : Ω, IsIntegral ℤ b → A.valuation (g b - s b) < 1 := by sorry
