-- Prove2me | Theorems.hex_7a.hex_5a.Thm_GlobalTheory_SBRestrict_ext_add
-- name    : GlobalTheory.SBRestrict.ext_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:03.299223+00:00
-- url     : https://prove2.me/theorems/7a5a156c-9eab-40c4-aaf2-ea4e28f9c35a
-- title:
--   SBRestrict: ext add
-- statement:
--   The SBRestrict construction uses the ext add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L35-L38

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SBRestrict
variable {k : Type} [Field k] {Y Y' : Type}

theorem GlobalTheory.SBRestrict.ext_add (I : Set (Y × Y')) (s x : Matrix {p : Y × Y' // p ∉ I} Unit k) :
    ext I (s + x) = ext I s + ext I x := by sorry
