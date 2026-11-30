-- Prove2me | Theorems.hex_bc.hex_b4.Thm_GlobalTheory_MaschkeForms_isIrreducible_of_isAtom
-- name    : GlobalTheory.MaschkeForms.isIrreducible_of_isAtom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:42:38.746033+00:00
-- url     : https://prove2.me/theorems/bcb4ba85-66e4-5e30-8fa1-439979dd19f1
-- title:
--   Maschke Forms: is Irreducible of is Atom
-- statement:
--   The Maschke Forms construction uses the is Irreducible of is Atom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsIrreducibleOfIsAtom.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsIrreducibleOfIsAtom.lean#L15-L34

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleOfIsAtom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaschkeForms
open Representation
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.MaschkeForms.isIrreducible_of_isAtom {π : Representation ℂ G V} {U : Subrepresentation π}
    (hU : IsAtom U) : U.toRepresentation.IsIrreducible := by sorry
