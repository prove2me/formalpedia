-- Prove2me | Theorems.hex_6d.hex_61.Thm_GlobalTheory_FlagAnti_rename_swapAt_monomial
-- name    : GlobalTheory.FlagAnti.rename_swapAt_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:56:38.071817+00:00
-- url     : https://prove2.me/theorems/6d610eb4-77cf-5320-b995-2334693a1351
-- title:
--   Flag Anti: rename swap At monomial
-- statement:
--   The Flag Anti construction uses the rename swap At monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L70-L85

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagAnti.rename_swapAt_monomial (τ : ι) {a b : Fin N} {m : (ι × Fin N) →₀ ℕ} (h : m (τ, a) = m (τ, b)) (r : ℝ) :
    rename (swapAt τ a b) (monomial m r) = monomial m r := by sorry
