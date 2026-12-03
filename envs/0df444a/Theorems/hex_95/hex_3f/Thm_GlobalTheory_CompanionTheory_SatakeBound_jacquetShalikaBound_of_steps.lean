-- Prove2me | Theorems.hex_95.hex_3f.Thm_GlobalTheory_CompanionTheory_SatakeBound_jacquetShalikaBound_of_steps
-- name    : GlobalTheory.CompanionTheory.SatakeBound.jacquetShalikaBound_of_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:53:19.62986+00:00
-- url     : https://prove2.me/theorems/953f91a8-fbd4-5b3b-ae84-d614e9a124d8
-- title:
--   Satake Bound: jacquet Shalika Bound of steps
-- statement:
--   The Satake Bound construction uses the jacquet Shalika Bound of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetShalikaBoundOfSteps.lean#L12-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetShalikaBoundOfSteps.lean#L12-L55

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_52.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetShalikaBoundOfSteps
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.LFun PositivityTheory.JacquetShalikaLocal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound

theorem GlobalTheory.CompanionTheory.SatakeBound.jacquetShalikaBound_of_steps : ParameterUpperBound → liftZP_unit → ParameterAbsoluteValues → lift_levelP_alt₂ → G1 → G2 → G3 → G4 → GlobalTheory.Published.JacquetShalikaBound := by sorry
