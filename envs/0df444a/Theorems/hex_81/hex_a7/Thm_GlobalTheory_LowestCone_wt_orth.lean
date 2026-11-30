-- Prove2me | Theorems.hex_81.hex_a7.Thm_GlobalTheory_LowestCone_wt_orth
-- name    : GlobalTheory.LowestCone.wt_orth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:15.707275+00:00
-- url     : https://prove2.me/theorems/81a75ac8-7404-50a7-850e-81413ee66690
-- title:
--   Lowest Cone: wt orth
-- statement:
--   The Lowest Cone construction uses the wt orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KTypesUnitaryLowestWeightInCone.lean#L127-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KTypesUnitaryLowestWeightInCone.lean#L127-L138

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_b0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMatrixUnitStableSubspaceOfExtremal
import Definitions.hex_af.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KTypesUnitaryLowestWeightInCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
open GlobalTheory GlobalTheory.LowestCone
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.LowestCone.wt_orth {act : Mat p q →ₗ[ℂ] Module.End ℂ V} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (E : V →ₗ[ℂ] H)
    (hadj : ∀ Z x y, inner ℂ (E (act Z x)) (E y) = inner ℂ (E x) (E (act (adjZ Z) y)))
    {ν Λ : Ix p q → ℚ} (hne : ν ≠ Λ) {x e : V} (hx : x ∈ wtSub act ν) (he : e ∈ wtSub act Λ) :
    inner ℂ (E x) (E e) = 0 := by sorry
