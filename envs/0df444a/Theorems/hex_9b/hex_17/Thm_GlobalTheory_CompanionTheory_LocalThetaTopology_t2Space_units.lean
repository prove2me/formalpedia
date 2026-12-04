-- Prove2me | Theorems.hex_9b.hex_17.Thm_GlobalTheory_CompanionTheory_LocalThetaTopology_t2Space_units
-- name    : GlobalTheory.CompanionTheory.LocalThetaTopology.t2Space_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:25:18.495003+00:00
-- url     : https://prove2.me/theorems/9b1785d8-10e4-52f0-af6e-e525d873d6ed
-- title:
--   Local Theta Topology: t2 Space units
-- statement:
--   The Local Theta Topology construction uses the t2 Space units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnits.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnits.lean#L21-L22

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_fa.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalThetaTopology

theorem GlobalTheory.CompanionTheory.LocalThetaTopology.t2Space_units {M : Type} [Monoid M] [TopologicalSpace M] [T2Space M] : T2Space Mˣ := by sorry
