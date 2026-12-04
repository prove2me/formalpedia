-- Prove2me | Theorems.hex_c0.hex_63.Thm_GlobalTheory_FinOrbit_exists_perp_basis
-- name    : GlobalTheory.FinOrbit.exists_perp_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:51:39.363268+00:00
-- url     : https://prove2.me/theorems/c0632ee2-af10-5516-bc3d-7b6e8261c674
-- title:
--   Fin Orbit: exists perp basis
-- statement:
--   The Fin Orbit construction uses the exists perp basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTransitiveAdelicUnitLengthVectors.lean#L25-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTransitiveAdelicUnitLengthVectors.lean#L25-L86

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_6e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbedding
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSplitUnitVectorOrthComplement
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDualStatement
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectors
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinOrbit

theorem GlobalTheory.FinOrbit.exists_perp_basis {E : Type} [Field E] [StarRing E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (hd : J.det ≠ 0) (x : Fin n → E) (hx : star x ⬝ᵥ (J *ᵥ x) ≠ 0) :
    ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) E), m + 1 = n ∧ star x ᵥ* (J * A) = 0 ∧ (Aᴴ * J * A).det ≠ 0 := by sorry
