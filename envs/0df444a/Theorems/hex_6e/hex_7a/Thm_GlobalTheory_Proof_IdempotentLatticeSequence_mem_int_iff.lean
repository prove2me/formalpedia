-- Prove2me | Theorems.hex_6e.hex_7a.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_mem_int_iff
-- name    : GlobalTheory.Proof.IdempotentLatticeSequence.mem_int_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:19:33.372218+00:00
-- url     : https://prove2.me/theorems/6e7a6f98-0171-5752-a8da-3aa81d19f5c3
-- title:
--   Idempotent Lattice Sequence: mem int iff
-- statement:
--   The Idempotent Lattice Sequence construction uses the mem int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NatCastMemPrimeOf.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NatCastMemPrimeOf.lean#L13-L18

import Mathlib
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
import Definitions.hex_34.hex_a3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_DualBasesOfSeries
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.IdempotentLatticeSequence

theorem GlobalTheory.Proof.IdempotentLatticeSequence.mem_int_iff {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by sorry
