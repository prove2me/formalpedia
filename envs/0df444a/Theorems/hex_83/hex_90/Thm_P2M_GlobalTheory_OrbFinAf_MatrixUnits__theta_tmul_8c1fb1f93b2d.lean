-- Prove2me | Theorems.hex_83.hex_90.Thm_P2M_GlobalTheory_OrbFinAf_MatrixUnits__theta_tmul_8c1fb1f93b2d
-- name    : P2M_GlobalTheory_OrbFinAf_MatrixUnits__theta_tmul_8c1fb1f93b2d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:04:19.581587+00:00
-- url     : https://prove2.me/theorems/8390e0ff-5a00-5dab-8bf8-b44e8afa2241
-- title:
--   P2 M Global Theory Orb Fin Af Matrix Units  theta tmul 8c1fb1f93b2d: P2 M Global Theory Orb Fin Af Matrix Units  theta tmul 8c1fb1f93b2d
-- statement:
--   The P2 M Global Theory Orb Fin Af Matrix Units  theta tmul 8c1fb1f93b2d construction uses the P2 M Global Theory Orb Fin Af Matrix Units  theta tmul 8c1fb1f93b2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L55-L57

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
open Rat.HeightOneSpectrum

theorem P2M_GlobalTheory_OrbFinAf_MatrixUnits__theta_tmul_8c1fb1f93b2d (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p) [Fact (primesEquiv v.1 : ℕ).Prime]
    (r : ℚ_[(primesEquiv v.1 : ℕ)]) (c : G.C) :
    theta p G v (r ⊗ₜ c) = (adicCompletion.padicEquiv v.1).symm r ⊗ₜ c := by sorry

alias «GlobalTheory».«OrbFinAf».«MatrixUnits₂».«theta_tmul» := P2M_GlobalTheory_OrbFinAf_MatrixUnits__theta_tmul_8c1fb1f93b2d
