-- Prove2me | Theorems.hex_ad.hex_bc.Thm_Reformulated_AutPerF_Bst_smul_mem_plus
-- name    : Reformulated.AutPerF.Bst.smul_mem_plus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:00.895822+00:00
-- url     : https://prove2.me/theorems/adbc377e-2203-46e2-95a8-7ce656b828cd
-- title:
--   Bst: smul mem plus
-- statement:
--   The Bst construction uses the smul mem plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Topology.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Topology.lean#L136-L142

import Mathlib
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable (p : ℕ) [Fact p.Prime]
variable (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable {p R}
open Reformulated.AutPerF.Bst

theorem Reformulated.AutPerF.Bst.smul_mem_plus {G : Type*} [Group G] [MulSemiringAction G R] (g : G) {x : Bst p R}
    (hx : x ∈ plus p R) : g • x ∈ plus p R := by sorry
