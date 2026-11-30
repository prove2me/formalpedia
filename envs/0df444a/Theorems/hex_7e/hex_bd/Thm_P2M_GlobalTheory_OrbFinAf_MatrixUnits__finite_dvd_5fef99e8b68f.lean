-- Prove2me | Theorems.hex_7e.hex_bd.Thm_P2M_GlobalTheory_OrbFinAf_MatrixUnits__finite_dvd_5fef99e8b68f
-- name    : P2M_GlobalTheory_OrbFinAf_MatrixUnits__finite_dvd_5fef99e8b68f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:13:25.682032+00:00
-- url     : https://prove2.me/theorems/7ebdebd9-cea6-44ef-aea2-ec9b91e1daae
-- title:
--   P2 M Global Theory Orb Fin Af Matrix Units  finite dvd 5fef99e8b68f: P2 M Global Theory Orb Fin Af Matrix Units  finite dvd 5fef99e8b68f
-- statement:
--   The P2 M Global Theory Orb Fin Af Matrix Units  finite dvd 5fef99e8b68f construction uses the P2 M Global Theory Orb Fin Af Matrix Units  finite dvd 5fef99e8b68f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L94-L103

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_2e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAllStatement
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulMemSpan
import Definitions.hex_42.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralMatrixUnitsAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.MatrixUnits₂
open Rat.HeightOneSpectrum GlobalTheory.LKInvGood

theorem P2M_GlobalTheory_OrbFinAf_MatrixUnits__finite_dvd_5fef99e8b68f (p : ℕ) (N : ℕ) (hN : 0 < N) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ¬ (primesEquiv v.1 : ℕ) ∣ N := by sorry

alias «GlobalTheory».«OrbFinAf».«MatrixUnits₂».«finite_dvd» := P2M_GlobalTheory_OrbFinAf_MatrixUnits__finite_dvd_5fef99e8b68f
