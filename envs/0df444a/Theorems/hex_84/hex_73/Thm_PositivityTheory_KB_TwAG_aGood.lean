-- Prove2me | Theorems.hex_84.hex_73.Thm_PositivityTheory_KB_TwAG_aGood
-- name    : PositivityTheory.KB.TwAG.aGood
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:12.333591+00:00
-- url     : https://prove2.me/theorems/8473da02-ad51-5c2b-b693-f93b5c33384a
-- title:
--   Tw AG: a Good
-- statement:
--   The Tw AG construction uses the a Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/MatOne.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/MatOne.lean#L70-L85

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_ContDiffAtComp
import Definitions.hex_74.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_MatOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL Topology Filter
open scoped ContDiff
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwAG
open BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.TwAG.aGood : BlockInvariants.AGood := by sorry
