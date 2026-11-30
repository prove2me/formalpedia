-- Prove2me | Theorems.hex_ce.hex_3d.Thm_UpperTheory_V_pK_pOne_prime_conditions
-- name    : UpperTheory.V.pK_pOne_prime_conditions
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:39.633476+00:00
-- url     : https://prove2.me/theorems/ce3d87e8-5994-4fe6-b6c0-091c62e4e2c5
-- title:
--   V: p K p One prime conditions
-- statement:
--   The V construction uses the p K p One prime conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/primesex.lean#L66-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/primesex.lean#L66-L98

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_80.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_primesex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HC UpperTheory.Top UpperTheory.V

theorem UpperTheory.V.pK_pOne_prime_conditions :
    ∀ ψ : PChar, ((pK ψ).Prime ∧ pK ψ % 4 = 3 ∧ 7 ≤ pK ψ ∧ (pK ψ).Coprime ψ.N) ∧
      ((pOne ψ).Prime ∧ pOne ψ ≡ 1 [MOD ordCompl[2] (ordC ψ)] ∧ (pOne ψ).Coprime (2 * ψ.N * pK ψ)) ∧ Module.finrank ℚ (Kstar (pK ψ)) = 2 := by sorry
