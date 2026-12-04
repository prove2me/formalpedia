-- Prove2me | Theorems.hex_d9.hex_d7.Thm_UpperTheory_V_Af_Fin_extension_zero_sub
-- name    : UpperTheory.V.Af.Fin.extension_zero_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:03.941873+00:00
-- url     : https://prove2.me/theorems/d9d7a2f4-0b96-5225-9c42-6c9c72cc6d41
-- title:
--   Fin: extension zero sub
-- statement:
--   The Fin construction uses the extension zero sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L35-L36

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
variable {a n : ℕ} (e : Fin a ↪ Fin n) (R : Type) [CommRing R]
variable {R}

theorem UpperTheory.V.Af.Fin.extension_zero_sub (X Y : Matrix (Fin a) (Fin a) R) : ext0 e (X - Y) = ext0 e X - ext0 e Y := by sorry
