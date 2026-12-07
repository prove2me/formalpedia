-- Prove2me | Theorems.hex_da.hex_4e.Thm_GlobalTheory_HoweR_coinv_cycMod
-- name    : GlobalTheory.HoweR.coinv_cycMod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:47:45.5428+00:00
-- url     : https://prove2.me/theorems/da4eafae-06ee-5c8c-9e65-3dd4597cd729
-- title:
--   Howe R: coinv cyc Mod
-- statement:
--   The Howe R construction uses the coinv cyc Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantsHighestWeightCyclicMultiplicityOne.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantsHighestWeightCyclicMultiplicityOne.lean#L143-L152

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_1e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGenerated
import Definitions.hex_36.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoinvTopOrRat
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_19.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHighestWeightLiftModStableSubspaceStatement
import Definitions.hex_de.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionIsLocallyBlockUnitaryStatement
import Definitions.hex_48.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariantsStatement
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantsHighestWeightCyclicMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section

theorem GlobalTheory.HoweR.coinv_cycMod : ∀ (P Q R S : ℕ) (x : ℂ), CycMod (fockAct2 P Q R S) (coinv P Q R S x) := by sorry
