-- Prove2me | Theorems.hex_6e.hex_fa.Thm_UpperTheory_V_AlgebraTools_exists_lift_ker_eq
-- name    : UpperTheory.V.AlgebraTools.exists_lift_ker_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:16:58.446138+00:00
-- url     : https://prove2.me/theorems/6efa01ff-0112-4c4c-b70f-b60a29714521
-- title:
--   Algebra Tools: exists lift ker eq
-- statement:
--   The Algebra Tools construction uses the exists lift ker eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaOverLift.lean#L51-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaOverLift.lean#L51-L127

import Mathlib
import Definitions.hex_b9.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaOverLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.exists_lift_ker_eq :
    ∀ (R S A : Type) [CommRing R] [CommRing S] [CommRing A] [IsDomain A] [Algebra R S] (x : R →+* A)
      (ι : Type) (u : ι → S) (f : ι → Polynomial R), Algebra.adjoin R (Set.range u) = ⊤ →
      (∀ i, (f i).Monic ∧ Polynomial.aeval (u i) (f i) = 0 ∧ ((f i).map x).Splits) →
      ∀ P : Ideal S, P.IsPrime → P.comap (algebraMap R S) = RingHom.ker x →
      ∃ x' : S →+* A, x'.comp (algebraMap R S) = x ∧ RingHom.ker x' = P := by sorry
