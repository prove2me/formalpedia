-- Prove2me | Theorems.hex_cc.hex_16.Thm_GlobalTheory_Compare_TeichmullerRoots_roots_reverse_prod
-- name    : GlobalTheory.Compare.TeichmullerRoots.roots_reverse_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:53:31.897229+00:00
-- url     : https://prove2.me/theorems/cc16d10b-cfb7-5f6f-82da-09d3fd368903
-- title:
--   Teichmuller Roots: roots reverse prod
-- statement:
--   The Teichmuller Roots construction uses the roots reverse prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerRoots.lean#L89-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerRoots.lean#L89-L109

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_49.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FactorSeriesSupport
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.Compare GlobalTheory.Compare.TeichmullerRoots
open Formalism.BasicNotions Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.FactorSeriesSupport
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.Compare.TeichmullerRoots.roots_reverse_prod {F : Type} [Field F] (S : Multiset F) (hS : 0 ∉ S) :
    ((S.map fun x => X - C x).prod.reverse).roots = S.map fun x => x⁻¹ := by sorry
