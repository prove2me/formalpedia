-- Prove2me | Theorems.hex_72.hex_03.Thm_GlobalTheory_Cong_UnitPairing_exists_eq_smul_of_residue_eq_zero
-- name    : GlobalTheory.Cong.UnitPairing.exists_eq_smul_of_residue_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:53.355992+00:00
-- url     : https://prove2.me/theorems/7203c27c-c28b-4d6d-ac11-8491c56ba73a
-- title:
--   Unit Pairing: exists eq smul of residue eq zero
-- statement:
--   The Unit Pairing construction uses the exists eq smul of residue eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralUnitPairingOfIrreducibleReductionA.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralUnitPairingOfIrreducibleReductionA.lean#L54-L61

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
omit [IsFractionRing R k]

theorem GlobalTheory.Cong.UnitPairing.exists_eq_smul_of_residue_eq_zero {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ})
    {x : Fin a → R} (h : (fun i => residue R (x i)) = 0) : ∃ z : Fin a → R, x = ϖ • z := by sorry
