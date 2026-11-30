-- Prove2me | Theorems.hex_85.hex_09.Thm_GlobalTheory_Cong_UnitPairing_mem_intLattice
-- name    : GlobalTheory.Cong.UnitPairing.mem_intLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:53:43.705419+00:00
-- url     : https://prove2.me/theorems/850977aa-9019-4063-90d7-862ccbe15edb
-- title:
--   Unit Pairing: mem int Lattice
-- statement:
--   The Unit Pairing construction uses the mem int Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralUnitPairingOfIrreducibleReductionA.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralUnitPairingOfIrreducibleReductionA.lean#L16-L17

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralUnitPairingOfIrreducibleReductionA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.UnitPairing
open IsLocalRing
variable {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]
  [Algebra R k] [IsFractionRing R k] {a : ℕ}
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R k]

theorem GlobalTheory.Cong.UnitPairing.mem_intLattice {W : Submodule k (Fin a → k)} {x : Fin a → R} :
    x ∈ intLattice (R := R) W ↔ (fun i => algebraMap R k (x i)) ∈ W := by sorry
