-- Prove2me | Theorems.hex_c7.hex_4e.Thm_GlobalTheory_T_semilinear_lift_bijective_localization
-- name    : GlobalTheory.T.semilinear_lift_bijective_localization
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:09:03.812386+00:00
-- url     : https://prove2.me/theorems/c74ea80d-ced5-5cc2-8909-4c15571bcace
-- title:
--   T: semilinear lift bijective localization
-- statement:
--   The T construction uses the semilinear lift bijective localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearLiftBijectiveLocalizationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearLiftBijectiveLocalizationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearLiftBijectiveLocalization
import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_d5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearLiftBijectiveLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DeRham
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semilinear_lift_bijective_localization : ∀ {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (f : R) [IsLocalization.Away f R'] {M M' : Type 1} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] (ρ : M →ₛₗ[algebraMap R R'] M'), Function.Bijective (GlobalTheory.DeRham.liftSemi ρ) → (∀ m' : M', ∃ (n : ℕ) (x : M), algebraMap R R' f ^ n • m' = ρ x) ∧ ∀ x : M, ρ x = 0 → ∃ n : ℕ, f ^ n • x = 0 := by sorry
