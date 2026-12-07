-- Prove2me | Theorems.hex_89.hex_89.Thm_GlobalTheory_UnipMean_symplO_zero_left
-- name    : GlobalTheory.UnipMean.symplO_zero_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:07:28.002917+00:00
-- url     : https://prove2.me/theorems/89892246-b511-5010-8b90-94a63faf0344
-- title:
--   Unip Mean: sympl O zero left
-- statement:
--   The Unip Mean construction uses the sympl O zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalTargetPreservesIsotropicMean.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalTargetPreservesIsotropicMean.lean#L19-L21

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_0d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicMeanChangesByScalarOfTrivialActionStatement
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Definitions.hex_68.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalTargetPreservesIsotropicMean
import Theorems.hex_2a.hex_ef.Thm_GlobalTheory_PlaceModel_symplO_zero_left
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_SplitScalar_symplO_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean

theorem GlobalTheory.UnipMean.symplO_zero_left {D : D7} (V W : HSp D) (z : WO V W) : symplO V W 0 z = 0 := by sorry
