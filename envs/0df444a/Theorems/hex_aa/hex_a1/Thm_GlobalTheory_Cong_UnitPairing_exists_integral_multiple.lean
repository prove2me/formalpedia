-- Prove2me | Theorems.hex_aa.hex_a1.Thm_GlobalTheory_Cong_UnitPairing_exists_integral_multiple
-- name    : GlobalTheory.Cong.UnitPairing.exists_integral_multiple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:04.731222+00:00
-- url     : https://prove2.me/theorems/aaa1a3c4-f4d0-4f71-beda-f641d7011e62
-- title:
--   Unit Pairing: exists integral multiple
-- statement:
--   The Unit Pairing construction uses the exists integral multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralUnitPairingOfIrreducibleReductionA.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralUnitPairingOfIrreducibleReductionA.lean#L30-L39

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
omit [IsDiscreteValuationRing R]

theorem GlobalTheory.Cong.UnitPairing.exists_integral_multiple (y : Fin a → k) :
    ∃ d : R, d ≠ 0 ∧ ∃ x : Fin a → R,
      (fun i => algebraMap R k (x i)) = algebraMap R k d • y := by sorry
