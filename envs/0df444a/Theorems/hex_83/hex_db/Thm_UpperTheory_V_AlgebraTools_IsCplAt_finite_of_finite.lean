-- Prove2me | Theorems.hex_83.hex_db.Thm_UpperTheory_V_AlgebraTools_IsCplAt_finite_of_finite
-- name    : UpperTheory.V.AlgebraTools.IsCplAt.finite_of_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:23.856885+00:00
-- url     : https://prove2.me/theorems/83dbc710-aba5-486a-8d45-ab15a0754597
-- title:
--   Is Cpl At: finite of finite
-- statement:
--   The Is Cpl At construction uses the finite of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplFin.lean#L85-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplFin.lean#L85-L171

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_30.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplMap
import Definitions.hex_c5.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.IsCplAt.finite_of_finite :
    ∀ (Λ R : Type) [CommRing Λ] [IsNoetherianRing Λ] [CommRing R] [Algebra Λ R] [Module.Finite Λ R]
      (p : Ideal Λ) (q : Ideal R) (L B : Type) [CommRing L] [IsLocalRing L] [CommRing B] [IsLocalRing B]
      [Algebra Λ L] [Algebra R B] [Algebra L B] [Algebra Λ B] [IsScalarTower Λ R B] [IsScalarTower Λ L B],
      IsCplAt Λ p L → IsCplAt R q B → q.comap (algebraMap Λ R) = p → Module.Finite L B := by sorry
