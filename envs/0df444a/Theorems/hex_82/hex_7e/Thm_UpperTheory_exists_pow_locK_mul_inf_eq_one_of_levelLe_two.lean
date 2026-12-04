-- Prove2me | Theorems.hex_82.hex_7e.Thm_UpperTheory_exists_pow_locK_mul_inf_eq_one_of_levelLe_two
-- name    : UpperTheory.exists_pow_locK_mul_inf_eq_one_of_levelLe_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:58.045153+00:00
-- url     : https://prove2.me/theorems/827ef44a-7726-52e4-855e-7175925e1c3a
-- title:
--   Upper Theory: exists pow loc K mul inf eq one of level Le two
-- statement:
--   The Upper Theory construction uses the exists pow loc K mul inf eq one of level Le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsPowLocKMulInfEqOneOfLevelLeTwo.lean#L76-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsPowLocKMulInfEqOneOfLevelLeTwo.lean#L76-L140

import Mathlib
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_3a.hex_5a.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsPowLocKMulInfEqOneOfLevelLeTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Host

theorem UpperTheory.exists_pow_locK_mul_inf_eq_one_of_levelLe_two :
    ∀ (E : Type) [Field E] [NumberField E] (χ : Formalism.L2.Host.HChar E) (S : Finset (HeightOneSpectrum (𝓞 E))), (∀ v, v ∉ S → χ.UnrAt v) → (∀ v, χ.LevelLe v 2) → ∀ (P : HeightOneSpectrum (𝓞 E)) (k : Eˣ), ∃ (M : ℕ) (z : Eˣ), 0 < M ∧ P.valuation E (z : E) = P.valuation E (k : E) ^ M ∧ (∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → Q.valuation E (z : E) = 1) ∧ χ.locK P k ^ M * χ.inf z = 1 := by sorry
