-- Prove2me | Theorems.hex_8b.hex_56.Thm_GlobalTheory_FlagAnti_swapAt_swapAt
-- name    : GlobalTheory.FlagAnti.swapAt_swapAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:56:41.619515+00:00
-- url     : https://prove2.me/theorems/8b56a824-a1b2-5888-8955-97a9a4a78b90
-- title:
--   Flag Anti: swap At swap At
-- statement:
--   The Flag Anti construction uses the swap At swap At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L36-L40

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

theorem GlobalTheory.FlagAnti.swapAt_swapAt (τ : ι) (a b : Fin N) (x : ι × Fin N) : swapAt τ a b (swapAt τ a b x) = x := by sorry
