-- Prove2me | Theorems.hex_74.hex_ea.Thm_GlobalTheory_T_one_sub_prime_div_zeta_sub_one_mul_isUnit
-- name    : GlobalTheory.T.one_sub_prime_div_zeta_sub_one_mul_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:34.966619+00:00
-- url     : https://prove2.me/theorems/74ea503d-bafe-5179-a6bb-ed0ca1e1e01e
-- title:
--   T: one sub prime div zeta sub one mul is Unit
-- statement:
--   The T construction uses the one sub prime div zeta sub one mul is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneSubPrimeDivZetaSubOneMulIsUnitStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneSubPrimeDivZetaSubOneMulIsUnitStatement.lean#L7-L9

import Mathlib
import Definitions.hex_e2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubPrimeDivZetaSubOneMulIsUnit
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_ff.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubPrimeDivZetaSubOneMulIsUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.one_sub_prime_div_zeta_sub_one_mul_isUnit : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (j : ℕ), 1 ≤ j → ∀ y : Ω, IsInt p y →
  1 - (p : Ω) / (T.ζ j - 1) * y ≠ 0 ∧ IsInt p (1 - (p : Ω) / (T.ζ j - 1) * y)⁻¹ := by sorry
