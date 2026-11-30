-- Prove2me | Theorems.hex_68.hex_69.Thm_P2M_GlobalTheory_OrbFinAf_MatrixUnits__isIntV_theta_locOrder_52b394ba5600
-- name    : P2M_GlobalTheory_OrbFinAf_MatrixUnits__isIntV_theta_locOrder_52b394ba5600
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:04:01.129518+00:00
-- url     : https://prove2.me/theorems/6869c1ca-9dd3-5a58-a4cb-7c9bca5adf11
-- title:
--   P2 M Global Theory Orb Fin Af Matrix Units  is Int V theta loc Order 52b394ba5600: P2 M Global Theory Orb Fin Af Matrix Units  is Int V theta loc Order 52b394ba5600
-- statement:
--   The P2 M Global Theory Orb Fin Af Matrix Units  is Int V theta loc Order 52b394ba5600 construction uses the P2 M Global Theory Orb Fin Af Matrix Units  is Int V theta loc Order 52b394ba5600 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L73-L92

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

theorem P2M_GlobalTheory_OrbFinAf_MatrixUnits__isIntV_theta_locOrder_52b394ba5600 (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p)
    [Fact (primesEquiv v.1 : ℕ).Prime] (OB : Subring G.C)
    (hO : ∀ x ∈ OB, IsIntV G v ((1 : Qv v) ⊗ₜ[ℚ] x)) (h1 : IsIntV G v 1)
    (hmul : ∀ y z : Qv v ⊗[ℚ] G.C, IsIntV G v y → IsIntV G v z → IsIntV G v (y * z))
    (y : ℚ_[(primesEquiv v.1 : ℕ)] ⊗[ℚ] G.C) (hy : y ∈ locOrder (primesEquiv v.1 : ℕ) OB) :
    IsIntV G v (theta p G v y) := by sorry

alias «GlobalTheory».«OrbFinAf».«MatrixUnits₂».«isIntV_theta_locOrder» := P2M_GlobalTheory_OrbFinAf_MatrixUnits__isIntV_theta_locOrder_52b394ba5600
