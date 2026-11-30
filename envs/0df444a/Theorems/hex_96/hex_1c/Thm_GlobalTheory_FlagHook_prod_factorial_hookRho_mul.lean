-- Prove2me | Theorems.hex_96.hex_1c.Thm_GlobalTheory_FlagHook_prod_factorial_hookRho_mul
-- name    : GlobalTheory.FlagHook.prod_factorial_hookRho_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:47:35.066128+00:00
-- url     : https://prove2.me/theorems/961cf62b-5bf3-4efd-bd1b-27067067face
-- title:
--   Flag Hook: prod factorial hook Rho mul
-- statement:
--   The Flag Hook construction uses the prod factorial hook Rho mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookQuotientCoefficientBound.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookQuotientCoefficientBound.lean#L18-L46

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatioStatement
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook

theorem GlobalTheory.FlagHook.prod_factorial_hookRho_mul (N k r : ℕ) (hr : r < N) :
    (∏ c, (hookRho N k r c).factorial) * (N - 1 - r).factorial =
      (∏ c, (rho N c).factorial) * (N - 1 + (k - r)).factorial := by sorry
