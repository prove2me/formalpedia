-- Prove2me | Theorems.hex_82.hex_5c.Thm_Formalism_MainNotions_StandardLattice_theorem_three_hypotheses_of_multiplicity
-- name    : Formalism.MainNotions.StandardLattice.theorem_three_hypotheses_of_multiplicity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:50:45.511812+00:00
-- url     : https://prove2.me/theorems/825cf303-75f2-57f9-bd13-21d81c4129d8
-- title:
--   Standard Lattice: theorem three hypotheses of multiplicity
-- statement:
--   The Standard Lattice construction uses the theorem three hypotheses of multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/TheoremThreeHypothesesOfMultiplicity.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/TheoremThreeHypothesesOfMultiplicity.lean#L11-L12

import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_63.hex_57.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForK
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice

theorem Formalism.MainNotions.StandardLattice.theorem_three_hypotheses_of_multiplicity (D : Formalism.BasicNotions.D7) (hF : Formalism.MainNotions.PlaceDegreeData.DiscreteSeriesLowestKTypeFormula D) (hM : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) : Adm3 D := by sorry
