-- Prove2me | Theorems.hex_58.hex_3c.Thm_GlobalTheory_LocTriv_map_invol
-- name    : GlobalTheory.LocTriv.map_invol
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:12:41.43681+00:00
-- url     : https://prove2.me/theorems/583cec37-9aab-5844-ae6b-c359fc9b838a
-- title:
--   Loc Triv: map invol
-- statement:
--   The Loc Triv construction uses the map invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteBadPlacesPairs.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteBadPlacesPairs.lean#L40-L46

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompactUnitaryAdelicImageIntegral
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyAdicIntegralSpanClosedMulStarStatement
import Definitions.hex_d0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjugatorsDifferByCentralizerStatement
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostAllPlacesTwistedUnitIntegral
import Definitions.hex_b4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitEqNormAlmostAllPlacesStatement
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteBadPlacesPairs
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LocTriv

theorem GlobalTheory.LocTriv.map_invol {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (c : L →ₐ[ℚ] L)
    (hcc : ∀ x, c (c x) = x) (z : K ⊗[ℚ] L) :
    Algebra.TensorProduct.map (AlgHom.id ℚ K) c (Algebra.TensorProduct.map (AlgHom.id ℚ K) c z) = z := by sorry
