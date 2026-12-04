-- Prove2me | Theorems.hex_af.hex_58.Thm_GlobalTheory_EquivHomIrr_intertwining_eq_zero_of_isEmpty
-- name    : GlobalTheory.EquivHomIrr.intertwining_eq_zero_of_isEmpty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:43:39.733516+00:00
-- url     : https://prove2.me/theorems/af58b2ec-cb76-50b3-b402-be9c7a44a65c
-- title:
--   Equiv Hom Irr: intertwining eq zero of is Empty
-- statement:
--   The Equiv Hom Irr construction uses the intertwining eq zero of is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EquivariantHomMultiplicityFreeIrreducible.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EquivariantHomMultiplicityFreeIrreducible.lean#L33-L39

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EquivariantHomMultiplicityFreeIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.EquivHomIrr

theorem GlobalTheory.EquivHomIrr.intertwining_eq_zero_of_isEmpty {G V A : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup A] [Module ℂ A] (ρ : Representation ℂ G V) (α : Representation ℂ G A)
    (hρ : ρ.IsIrreducible) (hα : α.IsIrreducible) (hne : IsEmpty (ρ.Equiv α))
    (f : ρ.IntertwiningMap α) : f = 0 := by sorry
