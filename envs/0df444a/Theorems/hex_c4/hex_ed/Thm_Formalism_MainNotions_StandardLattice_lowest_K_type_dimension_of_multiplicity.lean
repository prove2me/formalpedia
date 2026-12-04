-- Prove2me | Theorems.hex_c4.hex_ed.Thm_Formalism_MainNotions_StandardLattice_lowest_K_type_dimension_of_multiplicity
-- name    : Formalism.MainNotions.StandardLattice.lowest_K_type_dimension_of_multiplicity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:09:28.312221+00:00
-- url     : https://prove2.me/theorems/c4ed64dd-7f55-59b8-917f-c3a2e5245326
-- title:
--   Standard Lattice: lowest K type dimension of multiplicity
-- statement:
--   The Standard Lattice construction uses the lowest K type dimension of multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/TheoremThreeHypothesesOfMultiplicity.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/TheoremThreeHypothesesOfMultiplicity.lean#L8-L9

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

theorem Formalism.MainNotions.StandardLattice.lowest_K_type_dimension_of_multiplicity (D : Formalism.BasicNotions.D7) (hM : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) : FamilyMassLastLine D := by sorry
