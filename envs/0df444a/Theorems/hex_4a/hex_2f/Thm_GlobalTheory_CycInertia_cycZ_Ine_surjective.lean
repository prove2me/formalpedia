-- Prove2me | Theorems.hex_4a.hex_2f.Thm_GlobalTheory_CycInertia_cycZ_Ine_surjective
-- name    : GlobalTheory.CycInertia.cycZ_Ine_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:08.664469+00:00
-- url     : https://prove2.me/theorems/4a2f5370-e46b-44ae-a0f5-a4e95deade71
-- title:
--   Cyc Inertia: cyc Z Ine surjective
-- statement:
--   The Cyc Inertia construction uses the cyc Z Ine surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicCharInertiaSurjective.lean#L63-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicCharInertiaSurjective.lean#L63-L96

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrimeStatement
import Definitions.hex_57.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRatStatement
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField Polynomial
open GlobalTheory GlobalTheory.CycInertia

theorem GlobalTheory.CycInertia.cycZ_Ine_surjective : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ)
    [Fact l.Prime] (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 → ∀ v : ℤ_[l]ˣ,
    ∃ σ ∈ Ine (F := ℚ) A, cycZ (F := ℚ) (Ω := Ω) l σ = v := by sorry
