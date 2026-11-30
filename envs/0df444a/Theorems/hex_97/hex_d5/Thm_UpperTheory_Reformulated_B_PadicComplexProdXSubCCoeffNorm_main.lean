-- Prove2me | Theorems.hex_97.hex_d5.Thm_UpperTheory_Reformulated_B_PadicComplexProdXSubCCoeffNorm_main
-- name    : UpperTheory.Reformulated.B.PadicComplexProdXSubCCoeffNorm.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:28.406601+00:00
-- url     : https://prove2.me/theorems/97d5d870-1d01-461f-9fdc-756a3f414338
-- title:
--   Padic Complex Prod XSub CCoeff Norm: main
-- statement:
--   The Padic Complex Prod XSub CCoeff Norm construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FirstStatementF.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FirstStatementF.lean#L10-L38

import Mathlib
import Definitions.hex_77.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] UpperTheory.Reformulated.B.PadicComplexProdXSubCCoeffNorm.aux1

theorem UpperTheory.Reformulated.B.PadicComplexProdXSubCCoeffNorm.main :
    ∀ {p : Nat.Primes} (s : Multiset ℂ_[(↑p : ℕ)]),
      (∀ r ∈ s, ‖r‖ ≤ (1 : ℝ)) →
        ∀ (i : ℕ),
          ‖(Multiset.map (fun (r : ℂ_[(↑p : ℕ)]) ↦ Polynomial.X - (Polynomial.C : ℂ_[(↑p : ℕ)] → Polynomial ℂ_[(↑p : ℕ)]) r)
                      s).prod.coeff
                i‖ ≤
            (1 : ℝ) := by sorry
