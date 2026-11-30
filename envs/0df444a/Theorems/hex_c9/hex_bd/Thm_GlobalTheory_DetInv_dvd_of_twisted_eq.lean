-- Prove2me | Theorems.hex_c9.hex_bd.Thm_GlobalTheory_DetInv_dvd_of_twisted_eq
-- name    : GlobalTheory.DetInv.dvd_of_twisted_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:54:05.786749+00:00
-- url     : https://prove2.me/theorems/c9bd6ddc-2728-4d97-a603-6102cfc879d6
-- title:
--   Det Inv: dvd of twisted eq
-- statement:
--   The Det Inv construction uses the dvd of twisted eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfTwistedEq.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfTwistedEq.lean#L8-L29

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfTwistedEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.dvd_of_twisted_eq :
    ∀ (R : Type) [CommRing R] (ψ : R →+* R) (m Δ Δs Δ' g b : R), m ∈ nonZeroDivisors R →
      Δ * Δs = m → Δ = g * ψ Δ → Δ' = g * b * ψ Δ' →
      (∀ z w : R, z * ψ m = m * w * ψ z → m ∣ z) → Δ ∣ Δ' := by sorry
