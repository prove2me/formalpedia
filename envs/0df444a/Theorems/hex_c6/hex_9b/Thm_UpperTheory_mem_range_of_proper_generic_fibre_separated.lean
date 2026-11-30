-- Prove2me | Theorems.hex_c6.hex_9b.Thm_UpperTheory_mem_range_of_proper_generic_fibre_separated
-- name    : UpperTheory.mem_range_of_proper_generic_fibre_separated
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:11.860526+00:00
-- url     : https://prove2.me/theorems/c69b3cfc-18a9-442a-9133-118a6a3e66a4
-- title:
--   Upper Theory: mem range of proper generic fibre separated
-- statement:
--   The Upper Theory construction uses the mem range of proper generic fibre separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MemRangeOfProperGenericFibreSeparated.lean#L8-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MemRangeOfProperGenericFibreSeparated.lean#L8-L82

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_67.hex_78.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSpecializesLiftGenericBaseChange
import Definitions.hex_6f.hex_98.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MemRangeOfProperGenericFibreSeparated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
set_option maxHeartbeats 400000

theorem UpperTheory.mem_range_of_proper_generic_fibre_separated :
    ∀ (R Ω : Type) [CommRing R] [IsDomain R] [Field Ω] [Algebra R Ω], Function.Injective (algebraMap R Ω) → ∀ {B Y D C : Scheme.{0}} (ι : Sp R ⟶ B) [IsOpenImmersion ι] (π : Y ⟶ B) [IsSeparated π] [IrreducibleSpace Y] (j : D ⟶ Y) [IsOpenImmersion j], Dense (Set.range j) → ∀ (q : D ⟶ Sp R), j ≫ π = q ≫ ι → ∀ (c : C ⟶ Sp Ω) [IsProper c] (v : C ⟶ D), IsPullback v c q (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) → ∀ (y : Y), π y ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι) → y ∈ Set.range j := by sorry
