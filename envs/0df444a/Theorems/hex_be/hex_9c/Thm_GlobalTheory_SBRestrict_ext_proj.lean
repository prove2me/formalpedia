-- Prove2me | Theorems.hex_be.hex_9c.Thm_GlobalTheory_SBRestrict_ext_proj
-- name    : GlobalTheory.SBRestrict.ext_proj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:00:01.362875+00:00
-- url     : https://prove2.me/theorems/be9cf23c-a1c9-46c1-a9cb-48ad07593d5d
-- title:
--   SBRestrict: ext proj
-- statement:
--   The SBRestrict construction uses the ext proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L25-L30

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

theorem GlobalTheory.SBRestrict.ext_proj (I : Set (Y × Y')) (t : Matrix Y Y' k) (ht : ∀ r q, (r, q) ∈ I → t r q = 0) :
    ext I (proj I t) = t := by sorry
