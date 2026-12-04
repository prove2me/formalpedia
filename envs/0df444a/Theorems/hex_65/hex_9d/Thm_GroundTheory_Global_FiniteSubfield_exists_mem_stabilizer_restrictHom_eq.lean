-- Prove2me | Theorems.hex_65.hex_9d.Thm_GroundTheory_Global_FiniteSubfield_exists_mem_stabilizer_restrictHom_eq
-- name    : GroundTheory.Global.FiniteSubfield.exists_mem_stabilizer_restrictHom_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:31:09.67849+00:00
-- url     : https://prove2.me/theorems/659daf83-659e-59dd-aa69-0d2fe24fe8e2
-- title:
--   Finite Subfield: exists mem stabilizer restrict Hom eq
-- statement:
--   The Finite Subfield construction uses the exists mem stabilizer restrict Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/PrimesAbove.lean#L59-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/PrimesAbove.lean#L59-L76

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield
variable (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
variable {P}

theorem GroundTheory.Global.FiniteSubfield.exists_mem_stabilizer_restrictHom_eq {F E : FiniteSubfield} [Fact (F ≤ E)]
    [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal] (τ : F.1.fixingSubgroup)
    (hτ : restrictHom (E := E) τ ∈ MulAction.stabilizer (E.1 ≃ₐ[F.1] E.1) (placeBelow P hP E).asIdeal) :
    ∃ σ : F.1.fixingSubgroup, (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) ∈ MulAction.stabilizer (ℚ̄ ≃ₐ[ℚ] ℚ̄) P ∧
      restrictHom (E := E) σ = restrictHom (E := E) τ := by sorry
