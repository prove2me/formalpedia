-- Prove2me | Theorems.hex_7c.hex_d3.Thm_UpperTheory_V_Af_Fin_rt_apply
-- name    : UpperTheory.V.Af.Fin.rt_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:21:10.580432+00:00
-- url     : https://prove2.me/theorems/7cd3269f-a4f1-50f2-9d9c-8d0596c17935
-- title:
--   Fin: rt apply
-- statement:
--   The Fin construction uses the rt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L222-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L222-L225

import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Fin
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
variable {K n}

theorem UpperTheory.V.Af.Fin.rt_apply (g : AdelicGLn.AdelicGL K n) (φ : archSmooth K n) (x : AdelicGLn.AdelicGL K n) :
    (rt g φ).1 x = φ.1 (x * g) := by sorry
