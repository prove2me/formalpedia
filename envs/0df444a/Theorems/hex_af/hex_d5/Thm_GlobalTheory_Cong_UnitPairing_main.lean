-- Prove2me | Theorems.hex_af.hex_d5.Thm_GlobalTheory_Cong_UnitPairing_main
-- name    : GlobalTheory.Cong.UnitPairing.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:55.210574+00:00
-- url     : https://prove2.me/theorems/afd564c8-040c-45bf-8b9b-da570a075c62
-- title:
--   Unit Pairing: main
-- statement:
--   The Unit Pairing construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralUnitPairingOfIrreducibleReductionA.lean#L63-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralUnitPairingOfIrreducibleReductionA.lean#L63-L213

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

theorem GlobalTheory.Cong.UnitPairing.main (B : Matrix (Fin a) (Fin a) R)
    (hB : ∀ W : Submodule (ResidueField R) (Fin a → ResidueField R),
      (∀ v ∈ W, (B.map (residue R)).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (W : Submodule k (Fin a → k)) (hW0 : W ≠ ⊥) (hWt : W ≠ ⊤) :
    ∃ w f : Fin a → R, (fun i => algebraMap R k (w i)) ∈ W ∧
      (∀ y ∈ W, (fun i => algebraMap R k (f i)) ⬝ᵥ y = 0) ∧ IsUnit (f ⬝ᵥ B.mulVec w) := by sorry
