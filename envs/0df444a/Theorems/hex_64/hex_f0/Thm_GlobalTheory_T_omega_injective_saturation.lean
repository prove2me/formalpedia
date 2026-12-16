-- Prove2me | Theorems.hex_64.hex_f0.Thm_GlobalTheory_T_omega_injective_saturation
-- name    : GlobalTheory.T.omega_injective_saturation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:07:04.705491+00:00
-- url     : https://prove2.me/theorems/64f0e090-c61d-5556-91f3-5ea54e5a42e2
-- title:
--   T: omega injective saturation
-- statement:
--   The T construction uses the omega injective saturation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaInjectiveSaturationStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaInjectiveSaturationStatement.lean#L9-L10

import Mathlib
import Definitions.hex_61.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturation
import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturationStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.omega_injective_saturation : GlobalTheory.Published.BarsottiTateDieudonne.WittModule → ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (h : (p : R) = 0) (G H : PDivGroup p R) (f : G ⟶ H), Function.Injective (omegaMap G H f) → (∀ x : G.VecExt, ∃ r : R, r ≠ 0 ∧ r • x ∈ LinearMap.range (vecExtMap f)) → (∀ (r : R) (w : G.omega), r ≠ 0 → r • w ∈ LinearMap.range (omegaMap G H f) → w ∈ LinearMap.range (omegaMap G H f)) ∧ Function.Surjective (vecExtMap f) := by sorry
