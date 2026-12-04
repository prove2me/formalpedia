-- Prove2me | Theorems.hex_b9.hex_9c.Thm_GlobalTheory_ColParam_card_weightX
-- name    : GlobalTheory.ColParam.card_weightX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:13:28.811588+00:00
-- url     : https://prove2.me/theorems/b99ce30e-d8ae-5bdd-aa9d-f6327ef9fcbf
-- title:
--   Col Param: card weight X
-- statement:
--   The Col Param construction uses the card weight X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridRowRealParameterSuccAllPlusLowestWeights.lean#L136-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridRowRealParameterSuccAllPlusLowestWeights.lean#L136-L147

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ColParam
open GlobalTheory.Grid Finset
variable (D : D7) (τ : D.what₂.Tau)
local notation "Γ" => grid D τ

theorem GlobalTheory.ColParam.card_weightX {j : ℕ} (hj : j ≤ D.R.m) : ((Γ).weightX j).card = GlobalTheory.ChiGrid.rankX D j := by sorry
