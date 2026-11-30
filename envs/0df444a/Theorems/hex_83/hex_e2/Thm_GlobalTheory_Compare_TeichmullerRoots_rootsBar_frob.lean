-- Prove2me | Theorems.hex_83.hex_e2.Thm_GlobalTheory_Compare_TeichmullerRoots_rootsBar_frob
-- name    : GlobalTheory.Compare.TeichmullerRoots.rootsBar_frob
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:00:02.073444+00:00
-- url     : https://prove2.me/theorems/83e24fbc-9e8a-5ba6-84c4-aeb4ba51f323
-- title:
--   Teichmuller Roots: roots Bar frob
-- statement:
--   The Teichmuller Roots construction uses the roots Bar frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerRoots.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerRoots.lean#L20-L25

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_49.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FactorSeriesSupport
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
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

theorem GlobalTheory.Compare.TeichmullerRoots.rootsBar_frob (f : (ZMod g)[X]) : (rootsBar f).map (fun x => x ^ g) = rootsBar f := by sorry
