-- Prove2me | Theorems.hex_68.hex_3d.Thm_GlobalTheory_CompanionTheory_LocalThetaTopology_continuous_thF
-- name    : GlobalTheory.CompanionTheory.LocalThetaTopology.continuous_thF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:24:26.344654+00:00
-- url     : https://prove2.me/theorems/683df1b4-3092-5db9-a668-632c035407f2
-- title:
--   Local Theta Topology: continuous th F
-- statement:
--   The Local Theta Topology construction uses the continuous th F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnits.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnits.lean#L47-L52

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

theorem GlobalTheory.CompanionTheory.LocalThetaTopology.continuous_thF (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Continuous (thF E n) := by sorry
