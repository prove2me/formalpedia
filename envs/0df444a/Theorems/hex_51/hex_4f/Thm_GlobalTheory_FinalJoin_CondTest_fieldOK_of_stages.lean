-- Prove2me | Theorems.hex_51.hex_4f.Thm_GlobalTheory_FinalJoin_CondTest_fieldOK_of_stages
-- name    : GlobalTheory.FinalJoin.CondTest.fieldOK_of_stages
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:46.358631+00:00
-- url     : https://prove2.me/theorems/514fe97e-3d23-5b6c-8beb-3484da7d2ea3
-- title:
--   Cond Test: field OK of stages
-- statement:
--   The Cond Test construction uses the field OK of stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/IntegralOfMemIntAE.lean#L147-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/IntegralOfMemIntAE.lean#L147-L162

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

theorem GlobalTheory.FinalJoin.CondTest.fieldOK_of_stages (X : GlobalTheory.Mem.Stages) {p : ℕ} (hp : p = X.toD7.host.pde ∨ p = X.toD7.host.pde')
    (hz : zeta p ∈ FO X.toD7)
    (hc : GlobalTheory.CompRat.CurveOver (hostOfRecord X.toD7) (FO X.toD7) (X.toD7.host.g 0 * X.toD7.host.g 1 * p))
    (hk : OKPsi X.toD7) (hv : VolTieG X.toD7) (h0 : 0 ∉ X.toD7.host.levelPrimes) : FieldOK X.toD7 p := by sorry
