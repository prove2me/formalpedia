-- Prove2me | Theorems.hex_cf.hex_ec.Thm_P2M_GlobalTheory_OrbFinAf_MatrixUnits__exists_order_bfd35788353e
-- name    : P2M_GlobalTheory_OrbFinAf_MatrixUnits__exists_order_bfd35788353e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:04:19.686847+00:00
-- url     : https://prove2.me/theorems/cfec5d22-ce9d-5a6a-a6a7-9a80bdfbf60b
-- title:
--   P2 M Global Theory Orb Fin Af Matrix Units  exists order bfd35788353e: P2 M Global Theory Orb Fin Af Matrix Units  exists order bfd35788353e
-- statement:
--   The P2 M Global Theory Orb Fin Af Matrix Units  exists order bfd35788353e construction uses the P2 M Global Theory Orb Fin Af Matrix Units  exists order bfd35788353e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L15-L23

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_2e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAllStatement
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulMemSpan
import Definitions.hex_42.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralMatrixUnitsAtPlaces
import Theorems.hex_88.hex_a3.Thm_GlobalTheory_MultiplierOrders_exists_order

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

theorem P2M_GlobalTheory_OrbFinAf_MatrixUnits__exists_order_bfd35788353e (C : Type) [Ring C] [Algebra ℚ C] [FiniteDimensional ℚ C] :
    ∃ OB : Subring C, Module.Finite ℤ OB ∧ ∀ b : C, ∃ m : ℕ, 0 < m ∧ (m : C) * b ∈ OB := by sorry

alias «GlobalTheory».«OrbFinAf».«MatrixUnits₂».«exists_order» := P2M_GlobalTheory_OrbFinAf_MatrixUnits__exists_order_bfd35788353e
