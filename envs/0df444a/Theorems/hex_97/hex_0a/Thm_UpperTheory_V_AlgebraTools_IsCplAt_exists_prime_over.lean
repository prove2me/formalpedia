-- Prove2me | Theorems.hex_97.hex_0a.Thm_UpperTheory_V_AlgebraTools_IsCplAt_exists_prime_over
-- name    : UpperTheory.V.AlgebraTools.IsCplAt.exists_prime_over
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:52:33.641565+00:00
-- url     : https://prove2.me/theorems/970a8910-5e18-403f-b53d-6ddf7827d81b
-- title:
--   Is Cpl At: exists prime over
-- statement:
--   The Is Cpl At construction uses the exists prime over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplSpec.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplSpec.lean#L7-L35

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_db.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFlat
import Definitions.hex_92.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.IsCplAt.exists_prime_over :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (p : Ideal R) (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B], IsCplAt R p B →
      (∀ q : Ideal R, q.IsPrime → q ≤ p → ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap (algebraMap R B) = q) ∧
      (∀ a : R, algebraMap R B a = 0 → ∃ s : R, s ∉ p ∧ s * a = 0) := by sorry
