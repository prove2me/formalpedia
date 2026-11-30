-- Prove2me | Theorems.hex_c6.hex_21.Thm_GlobalTheory_T_eisenstein_algebraic_powerSeries_coeff_closure
-- name    : GlobalTheory.T.eisenstein_algebraic_powerSeries_coeff_closure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:06.910197+00:00
-- url     : https://prove2.me/theorems/c621d1ed-2b37-4de1-9f30-593bb68fe5dd
-- title:
--   T: eisenstein algebraic power Series coeff closure
-- statement:
--   The T construction uses the eisenstein algebraic power Series coeff closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinAlgebraicPowerSeriesCoeffClosureStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinAlgebraicPowerSeriesCoeffClosureStatement.lean#L12-L13

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinAlgebraicPowerSeriesCoeffClosure
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_58.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinAlgebraicPowerSeriesCoeffClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eisenstein_algebraic_powerSeries_coeff_closure : ∀ (L : Type) [Field L] [CharZero L] (A : Subring L) (b : PowerSeries L) (Q : Polynomial (PowerSeries L)), Q ≠ 0 → (∀ i k, PowerSeries.coeff k (Q.coeff i) ∈ A) → Q.eval b = 0 → ∃ S : Finset L, ∀ k, PowerSeries.coeff k b ∈ Subring.closure ((A : Set L) ∪ S) := by sorry
