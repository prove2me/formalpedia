-- Prove2me | Theorems.hex_62.hex_b5.Thm_GlobalTheory_FinalJoin_CondTest_normOne_one
-- name    : GlobalTheory.FinalJoin.CondTest.normOne_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:08.146471+00:00
-- url     : https://prove2.me/theorems/62b58ee0-21dd-57fa-a709-e6b90b0fc2df
-- title:
--   Cond Test: norm One one
-- statement:
--   The Cond Test construction uses the norm One one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/IntegralOfMemIntAE.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/IntegralOfMemIntAE.lean#L29-L29

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_14.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatLargeCoeff
import Definitions.hex_8f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealProperties
import Definitions.hex_de.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesRingOfIntegersFull
import Definitions.hex_6e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesHasRootOfUnity
import Definitions.hex_d5.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntegralOfMemIntAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.CondTest
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.FinalJoin.CondTest.normOne_one : NormOne (1 : (AfE D)ˣ) := by sorry
