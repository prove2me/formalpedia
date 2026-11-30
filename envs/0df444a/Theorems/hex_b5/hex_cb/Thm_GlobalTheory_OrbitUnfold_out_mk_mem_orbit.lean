-- Prove2me | Theorems.hex_b5.hex_cb.Thm_GlobalTheory_OrbitUnfold_out_mk_mem_orbit
-- name    : GlobalTheory.OrbitUnfold.out_mk_mem_orbit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:48:03.498286+00:00
-- url     : https://prove2.me/theorems/b5cb46c8-483b-537a-b099-506ea0b77d96
-- title:
--   Orbit Unfold: out mk mem orbit
-- statement:
--   The Orbit Unfold construction uses the out mk mem orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L12-L14

import Mathlib
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsEqFinsumConjClasses
import Definitions.hex_b9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumsOverConjugacyClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open GlobalTheory GlobalTheory.OrbitUnfold
variable {G Y Y' : Type} [Group G] [MulAction G Y] [MulAction G Y']

theorem GlobalTheory.OrbitUnfold.out_mk_mem_orbit (x : Y) :
    Quotient.out (Quotient.mk (orbitRel G Y) x) ∈ orbit G x := by sorry
