-- Prove2me | Theorems.hex_68.hex_c6.Thm_GlobalTheory_HeisRot_heisOp_rot_one
-- name    : GlobalTheory.HeisRot.heisOp_rot_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:14:04.138666+00:00
-- url     : https://prove2.me/theorems/68c6b898-9d96-5fb5-8422-014c6efa6dc9
-- title:
--   Heis Rot: heis Op rot one
-- statement:
--   The Heis Rot construction uses the heis Op rot one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHeisenbergOperatorOfCoordsRealISmulSignConjO.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHeisenbergOperatorOfCoordsRealISmulSignConjO.lean#L35-L39

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorOfCoordsRealISmulSignConjO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
open GlobalTheory GlobalTheory.HeisRot

theorem GlobalTheory.HeisRot.heisOp_rot_one (P Q R S : ℕ) (c : Matrix (Ix P Q) (Ix R S) ℂ) (t : ℝ) :
    heisOp (((t : ℂ) * Complex.I) • (Jm P Q * c * Jm R S)) 1 = ((t : ℂ) * Complex.I) • heisOp c 1 := by sorry
