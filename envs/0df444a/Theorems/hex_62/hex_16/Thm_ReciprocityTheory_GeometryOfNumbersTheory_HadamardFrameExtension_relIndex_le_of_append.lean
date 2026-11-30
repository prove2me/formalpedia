-- Prove2me | Theorems.hex_62.hex_16.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_relIndex_le_of_append
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.relIndex_le_of_append
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:02:57.34009+00:00
-- url     : https://prove2.me/theorems/62166c2f-70e7-443c-96b6-499f3c3d3142
-- title:
--   Hadamard Frame Extension: rel Index le of append
-- statement:
--   The Hadamard Frame Extension construction uses the rel Index le of append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/HadStA.lean#L98-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/HadStA.lean#L98-L164

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']

theorem ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.relIndex_le_of_append {E' : Submodule (𝓞 K) V'} {E : Submodule (𝓞 K) V} (hE : E.FG)
    (α : V' →ₗ[K] V) (hαE : ∀ x ∈ E', α x ∈ E) {a m : ℕ} (v : Fin a → V') (hv : IsFrame K E' v)
    (w' : Fin m → V) (hu : IsFrame K E (Fin.append (fun i => α (v i)) w')) :
    (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E'.toAddSubgroup ≤
      (Submodule.span (𝓞 K) (Set.range (Fin.append (fun i => α (v i)) w'))).toAddSubgroup.relIndex
        E.toAddSubgroup := by sorry
