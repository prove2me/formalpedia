-- Prove2me | Theorems.hex_52.hex_cd.Thm_GlobalTheory_SBRestrict_ext_mem
-- name    : GlobalTheory.SBRestrict.ext_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:21.134791+00:00
-- url     : https://prove2.me/theorems/52cd9e41-250a-44b9-bec2-efbd04bbf0f7
-- title:
--   SBRestrict: ext mem
-- statement:
--   The SBRestrict construction uses the ext mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L32-L33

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

theorem GlobalTheory.SBRestrict.ext_mem (I : Set (Y × Y')) (s : Matrix {p : Y × Y' // p ∉ I} Unit k) :
    ∀ r q, (r, q) ∈ I → ext I s r q = 0 := by sorry
