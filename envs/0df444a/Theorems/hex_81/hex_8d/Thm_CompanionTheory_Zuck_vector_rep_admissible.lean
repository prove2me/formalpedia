-- Prove2me | Theorems.hex_81.hex_8d.Thm_CompanionTheory_Zuck_vector_rep_admissible
-- name    : CompanionTheory.Zuck.vector_rep_admissible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:27:47.546071+00:00
-- url     : https://prove2.me/theorems/818d0b62-3355-544f-ae2b-31aeff74ded0
-- title:
--   Zuck: vector rep admissible
-- statement:
--   The Zuck construction uses the vector rep admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/DecompositionOfInjective.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/DecompositionOfInjective.lean#L64-L81

import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_51.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsFRepDualStandardUnitaryRep
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_e3.hex_df.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_DecompositionOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem CompanionTheory.Zuck.vector_rep_admissible : OKVr := by sorry
