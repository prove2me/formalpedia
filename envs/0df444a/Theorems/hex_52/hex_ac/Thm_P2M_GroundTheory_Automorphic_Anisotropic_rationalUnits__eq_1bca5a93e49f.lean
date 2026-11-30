-- Prove2me | Theorems.hex_52.hex_ac.Thm_P2M_GroundTheory_Automorphic_Anisotropic_rationalUnits__eq_1bca5a93e49f
-- name    : P2M_GroundTheory_Automorphic_Anisotropic_rationalUnits__eq_1bca5a93e49f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:26.790544+00:00
-- url     : https://prove2.me/theorems/52ac27c8-f05a-5a79-972f-70799157fc27
-- title:
--   P2 M Ground Theory Automorphic Anisotropic rational Units  eq 1bca5a93e49f: P2 M Ground Theory Automorphic Anisotropic rational Units  eq 1bca5a93e49f
-- statement:
--   The P2 M Ground Theory Automorphic Anisotropic rational Units  eq 1bca5a93e49f construction uses the P2 M Ground Theory Automorphic Anisotropic rational Units  eq 1bca5a93e49f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivisionCompact.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivisionCompact.lean#L53-L56

import Mathlib
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable (K : Type*) [Field K] [NumberField K] (D : Type*) [DivisionRing D] [Algebra K D]
attribute [local instance] adeleTensorTopology
attribute [local instance] isModuleTopology_adeleTensor
attribute [local instance] isTopologicalRing_adeleTensor
variable {K D}

theorem P2M_GroundTheory_Automorphic_Anisotropic_rationalUnits__eq_1bca5a93e49f (ξ : (K ⊗[K] D)ˣ) :
    rationalUnits' ξ = rationalUnits K D
      (Units.map (Algebra.TensorProduct.lid K D : K ⊗[K] D →ₐ[K] D).toRingHom.toMonoidHom ξ) := by sorry

alias «GroundTheory».«Automorphic».«Anisotropic».«rationalUnits'_eq» := P2M_GroundTheory_Automorphic_Anisotropic_rationalUnits__eq_1bca5a93e49f
