-- Prove2me | Theorems.hex_bb.hex_6e.Thm_UpperTheory_V_AlgebraTools_IsCplAt_quotient
-- name    : UpperTheory.V.AlgebraTools.IsCplAt.quotient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:13:56.85312+00:00
-- url     : https://prove2.me/theorems/bb6ed2bf-ad11-44c8-bdcd-43594896afe4
-- title:
--   Is Cpl At: quotient
-- statement:
--   The Is Cpl At construction uses the quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplQuot.lean#L71-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplQuot.lean#L71-L123

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_30.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplMap
import Definitions.hex_db.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFlat
import Definitions.hex_74.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.IsCplAt.quotient :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (p : Ideal R) (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B] (S : Type) [CommRing S] [Algebra R S] (q : Ideal S) (C : Type) [CommRing C] [IsLocalRing C]
      [Algebra S C] [Algebra B C] [Algebra R C] [IsScalarTower R S C] [IsScalarTower R B C],
      IsCplAt R p B → Function.Surjective (algebraMap R S) → q.comap (algebraMap R S) = p →
      Function.Surjective (algebraMap B C) →
      RingHom.ker (algebraMap B C) = (RingHom.ker (algebraMap R S)).map (algebraMap R B) → IsCplAt S q C := by sorry
