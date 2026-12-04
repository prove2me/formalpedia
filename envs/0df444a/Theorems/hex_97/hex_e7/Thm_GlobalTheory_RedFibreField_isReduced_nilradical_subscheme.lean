-- Prove2me | Theorems.hex_97.hex_e7.Thm_GlobalTheory_RedFibreField_isReduced_nilradical_subscheme
-- name    : GlobalTheory.RedFibreField.isReduced_nilradical_subscheme
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:53.968203+00:00
-- url     : https://prove2.me/theorems/97e74e09-b81f-5770-8328-c5e4782f1233
-- title:
--   Red Fibre Field: is Reduced nilradical subscheme
-- statement:
--   The Red Fibre Field construction uses the is Reduced nilradical subscheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalField.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalField.lean#L57-L61

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.RedFibreField
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open Scheme.IdealSheafData

theorem GlobalTheory.RedFibreField.isReduced_nilradical_subscheme (X : Scheme.{0}) : IsReduced X.nilradical.subscheme := by sorry
