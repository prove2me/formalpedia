-- Prove2me | Theorems.hex_c2.hex_2b.Thm_GlobalTheory_CycInertia_exists_mem_Ine_toZModPow
-- name    : GlobalTheory.CycInertia.exists_mem_Ine_toZModPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:53:08.190778+00:00
-- url     : https://prove2.me/theorems/c22be3be-d0ba-49b0-909c-fdfbe4d81d7d
-- title:
--   Cyc Inertia: exists mem Ine to ZMod Pow
-- statement:
--   The Cyc Inertia construction uses the exists mem Ine to ZMod Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicCharInertiaSurjective.lean#L19-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicCharInertiaSurjective.lean#L19-L61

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

theorem GlobalTheory.CycInertia.exists_mem_Ine_toZModPow (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ)
    [Fact l.Prime] (A : ValuationSubring Ω) (hA : A.valuation (l : Ω) < 1) (v : ℤ_[l]ˣ) (k : ℕ) :
    ∃ σ ∈ Ine (F := ℚ) A, PadicInt.toZModPow k ((cycZ ℚ Ω l σ : ℤ_[l]ˣ) : ℤ_[l]) =
      PadicInt.toZModPow k (v : ℤ_[l]) := by sorry
