-- Prove2me | Theorems.hex_70.hex_89.Thm_GlobalTheory_T_uniformizer_eq_pow_ramificationIdx_mul_unit_integralClosure
-- name    : GlobalTheory.T.uniformizer_eq_pow_ramificationIdx_mul_unit_integralClosure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:08:34.09673+00:00
-- url     : https://prove2.me/theorems/70890555-6b7c-40e2-9cd1-0413f9114717
-- title:
--   T: uniformizer eq pow ramification Idx mul unit integral Closure
-- statement:
--   The T construction uses the uniformizer eq pow ramification Idx mul unit integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerEqPowRamificationIdxMulUnitIntegralClStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerEqPowRamificationIdxMulUnitIntegralClStatement.lean#L6-L9

import Mathlib
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerEqPowRamificationIdxMulUnitIntegralCl
import Mathlib
import Definitions.hex_72.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerEqPowRamificationIdxMulUnitIntegralClStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniformizer_eq_pow_ramificationIdx_mul_unit_integralClosure : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D] (P : Ideal (integralClosure S L)) [P.IsMaximal], Irreducible π → algebraMap S (integralClosure S L) π ∈ P → ∃ ϖ : Localization.AtPrime P, Irreducible ϖ ∧ ∃ u : (Localization.AtPrime P)ˣ, algebraMap S (Localization.AtPrime P) π = ϖ ^ P.ramificationIdx S * (u : Localization.AtPrime P) := by sorry
