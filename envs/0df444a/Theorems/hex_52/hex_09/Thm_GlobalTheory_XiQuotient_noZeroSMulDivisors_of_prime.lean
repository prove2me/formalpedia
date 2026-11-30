-- Prove2me | Theorems.hex_52.hex_09.Thm_GlobalTheory_XiQuotient_noZeroSMulDivisors_of_prime
-- name    : GlobalTheory.XiQuotient.noZeroSMulDivisors_of_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:09:10.697545+00:00
-- url     : https://prove2.me/theorems/5209ae0b-30ef-574b-8dd2-49b7bbe3a674
-- title:
--   Xi Quotient: no Zero SMul Divisors of prime
-- statement:
--   The Xi Quotient construction uses the no Zero SMul Divisors of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L142-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L142-L158

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient

theorem GlobalTheory.XiQuotient.noZeroSMulDivisors_of_prime {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M]
    [Module ℤ_[l] M] (h : ∀ x : M, (l : ℤ_[l]) • x = 0 → x = 0) : NoZeroSMulDivisors ℤ_[l] M := by sorry
