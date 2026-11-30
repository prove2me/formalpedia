-- Prove2me | Theorems.hex_b2.hex_a1.Thm_GlobalTheory_SBRestrict_pair_ext
-- name    : GlobalTheory.SBRestrict.pair_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:59:58.435663+00:00
-- url     : https://prove2.me/theorems/b2a1f15a-a83b-41e1-872a-8959291350d3
-- title:
--   SBRestrict: pair ext
-- statement:
--   The SBRestrict construction uses the pair ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L41-L49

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
open Classical

theorem GlobalTheory.SBRestrict.pair_ext [Fintype Y] [Fintype Y'] (I : Set (Y × Y')) (s b : Matrix {p : Y × Y' // p ∉ I} Unit k) :
    ∑ r, ∑ q, ext I s r q * ext I b r q = ∑ r, ∑ q, b r q * s r q := by sorry
