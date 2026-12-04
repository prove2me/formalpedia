-- Prove2me | Theorems.hex_a9.hex_c4.Thm_UpperTheory_V_Af_Fin_isLie_lam
-- name    : UpperTheory.V.Af.Fin.isLie_lam
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:20.417114+00:00
-- url     : https://prove2.me/theorems/a9c42591-a785-5f65-a5f9-06b5dd37c3cc
-- title:
--   Fin: is Lie lam
-- statement:
--   The Fin construction uses the is Lie lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L189-L192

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

theorem UpperTheory.V.Af.Fin.isLie_lam : IsLie (lam K n) := by sorry
