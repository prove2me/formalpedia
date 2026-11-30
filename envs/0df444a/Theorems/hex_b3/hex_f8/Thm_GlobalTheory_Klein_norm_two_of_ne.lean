-- Prove2me | Theorems.hex_b3.hex_f8.Thm_GlobalTheory_Klein_norm_two_of_ne
-- name    : GlobalTheory.Klein.norm_two_of_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T00:02:42.202091+00:00
-- url     : https://prove2.me/theorems/b3f8a7f1-54fd-40f3-9bcd-4f019a74f78f
-- title:
--   Klein: norm two of ne
-- statement:
--   The Klein construction uses the norm two of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ReductionSetSubgroup.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ReductionSetSubgroup.lean#L73-L79

import Mathlib
import Definitions.hex_bb.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotRedOfMem
import Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassCurvePointOfLatticeAddOfGeneric
import Definitions.hex_df.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReductionSetSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Th1.F GlobalTheory.Klein
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.Klein

theorem GlobalTheory.Klein.norm_two_of_ne {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : ‖(2 : ℂ_[p])‖ = 1 := by sorry
