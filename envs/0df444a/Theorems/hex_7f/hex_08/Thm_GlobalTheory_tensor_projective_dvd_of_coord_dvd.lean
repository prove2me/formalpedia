-- Prove2me | Theorems.hex_7f.hex_08.Thm_GlobalTheory_tensor_projective_dvd_of_coord_dvd
-- name    : GlobalTheory.tensor_projective_dvd_of_coord_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:58.601598+00:00
-- url     : https://prove2.me/theorems/7f08f0da-8720-5d00-aa13-0be107a32cf9
-- title:
--   Global Theory: tensor projective dvd of coord dvd
-- statement:
--   The Global Theory construction uses the tensor projective dvd of coord dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorProjectiveDvdOfCoordDvd.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorProjectiveDvdOfCoordDvd.lean#L7-L35

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_0f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProjectiveDvdOfCoordDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.tensor_projective_dvd_of_coord_dvd :
    ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (N : Type) [AddCommGroup N] [Module O N] [Module.Projective O M] [Module.Projective O N] (a : O) (z : M ⊗[O] N), (∀ (φ : Module.Dual O M) (ψ : Module.Dual O N), a ∣ TensorProduct.dualDistrib O M N (φ ⊗ₜ ψ) z) → ∃ y, z = a • y := by sorry
