-- Prove2me | Theorems.hex_da.hex_49.Thm_GlobalTheory_T_integralClosure_projective_over_standardOpenRing
-- name    : GlobalTheory.T.integralClosure_projective_over_standardOpenRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:47.425008+00:00
-- url     : https://prove2.me/theorems/da495084-34d9-5b16-9f24-7f327c263862
-- title:
--   T: integral Closure projective over standard Open Ring
-- statement:
--   The T construction uses the integral Closure projective over standard Open Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureProjectiveOverStandardOpenRingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureProjectiveOverStandardOpenRingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRing
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integralClosure_projective_over_standardOpenRing : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ i, Module.Projective (rA k x {i}) (integralClosure (rA k x {i}) K) := by sorry
