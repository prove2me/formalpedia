-- Prove2me | Theorems.hex_ad.hex_7e.Thm_GlobalTheory_DetInv_tiltEquiv_coeff
-- name    : GlobalTheory.DetInv.tiltEquiv_coeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:36:09.38971+00:00
-- url     : https://prove2.me/theorems/ad7e661a-7309-5c87-88cc-b4368b982acf
-- title:
--   Det Inv: tilt Equiv coeff
-- statement:
--   The Det Inv construction uses the tilt Equiv coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLiftOfRingAutomorphism.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLiftOfRingAutomorphism.lean#L32-L39

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_e8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineThetaNatural
import Definitions.hex_41.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.tiltEquiv_coeff (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    (γ : O ≃+* O) (x : PreTilt O p) (n : ℕ) (y : O)
    (hy : PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : O)}) y) :
    PreTilt.coeff n (tiltEquiv p γ x) = Ideal.Quotient.mk (Ideal.span {(p : O)}) (γ y) := by sorry
