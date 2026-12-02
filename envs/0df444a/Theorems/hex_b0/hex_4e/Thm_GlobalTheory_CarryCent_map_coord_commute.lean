-- Prove2me | Theorems.hex_b0.hex_4e.Thm_GlobalTheory_CarryCent_map_coord_commute
-- name    : GlobalTheory.CarryCent.map_coord_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:29:09.290016+00:00
-- url     : https://prove2.me/theorems/b04ee813-92c5-5220-aed4-d87a57d8b22e
-- title:
--   Carry Cent: map coord commute
-- statement:
--   The Carry Cent construction uses the map coord commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapCentralizerRegularTwistedCentraliser.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapCentralizerRegularTwistedCentraliser.lean#L20-L35

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_cc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommute
import Definitions.hex_c8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormConjNormalizeAndDegreeOneStatement
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConjStatement
import Definitions.hex_79.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleFrobeniusTwistOrderFixedPointsStatement
import Definitions.hex_bb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCentralizerRegularTwistedCentraliser
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.CarryCent

theorem GlobalTheory.CarryCent.map_coord_commute {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) (Fin n) R)
    (hX : Commute X (N.map (algebraMap K R))) (f : R →ₗ[K] K) : Commute (X.map f) N := by sorry
