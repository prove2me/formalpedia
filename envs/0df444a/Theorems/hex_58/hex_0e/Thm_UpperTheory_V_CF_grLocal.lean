-- Prove2me | Theorems.hex_58.hex_0e.Thm_UpperTheory_V_CF_grLocal
-- name    : UpperTheory.V.CF.grLocal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:23.366219+00:00
-- url     : https://prove2.me/theorems/580eb51c-a681-5b6d-8c6e-9099f5aec9c6
-- title:
--   CF: gr Local
-- statement:
--   The CF construction uses the gr Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/GrLocal.lean#L8-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/GrLocal.lean#L8-L55

import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
import Definitions.hex_b6.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_GrMaxOf
import Definitions.hex_97.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_AugKer
import Definitions.hex_0d.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_GrLocal
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField UpperTheory.V.Kum UpperTheory.V.CF
open scoped Pointwise

theorem UpperTheory.V.CF.grLocal :
    ∀ (p : ℕ) [Fact p.Prime] (R G : Type) [CommRing R] [IsLocalRing R] [CommGroup G] [Finite G], (p : R) ∈ IsLocalRing.maximalIdeal R → IsPGroup p G → ∃ _ : IsLocalRing (MonoidAlgebra R G), IsLocalRing.maximalIdeal (MonoidAlgebra R G) = (IsLocalRing.maximalIdeal R).comap (aug R G) ∧ IsLocalRing.maximalIdeal (MonoidAlgebra R G) = (IsLocalRing.maximalIdeal R).map (algebraMap R (MonoidAlgebra R G)) ⊔ augIdeal R G ∧ ∀ x, IsUnit x ↔ IsUnit (aug R G x) := by sorry
