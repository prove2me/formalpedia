-- Prove2me | Theorems.hex_54.hex_9e.Thm_UpperTheory_exists_algEquiv_restrict_hom_of_algebraMap_compat
-- name    : UpperTheory.exists_algEquiv_restrict_hom_of_algebraMap_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:48:32.704636+00:00
-- url     : https://prove2.me/theorems/549e12c7-1c71-5635-9437-85629b3c4f49
-- title:
--   Upper Theory: exists alg Equiv restrict hom of algebra Map compat
-- statement:
--   The Upper Theory construction uses the exists alg Equiv restrict hom of algebra Map compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SimultaneousEigenspaces/ExistsAlgEquivRestrictHomOfAlgebraMapCompat.lean#L6-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SimultaneousEigenspaces/ExistsAlgEquivRestrictHomOfAlgebraMapCompat.lean#L6-L55

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_17.hex_02.Def_Development_AutomorphicArithmetic_SimultaneousEigenspaces_ExistsAlgEquivRestrictHomOfAlgebraMapCompat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV UpperTheory.Gal.Int.Geo TensorProduct

theorem UpperTheory.exists_algEquiv_restrict_hom_of_algebraMap_compat :
    ∀ (k K Ω Ω' : Type) [Field k] [Field K] [Field Ω] [Field Ω'] [Algebra k Ω] [IsAlgClosure k Ω] [Algebra K Ω'] (τ : k →+* K) (j : Ω →+* Ω'), (∀ x, j (algebraMap k Ω x) = algebraMap K Ω' (τ x)) → ∃ r : (Ω' ≃ₐ[K] Ω') →* (Ω ≃ₐ[k] Ω), ∀ σ' x, σ' (j x) = j (r σ' x) := by sorry
