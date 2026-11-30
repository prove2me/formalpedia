-- Prove2me | Theorems.hex_5a.hex_91.Thm_Formalism_MainNotions_flipOneThree_Pf_theorem_I_of_two_letter_clauses_contraction
-- name    : Formalism.MainNotions.flipOneThree.Pf.theorem_I_of_two_letter_clauses_contraction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:52:05.605119+00:00
-- url     : https://prove2.me/theorems/5a9165c0-68e6-4762-853d-0456802bd044
-- title:
--   Pf: theorem I of two letter clauses contraction
-- statement:
--   The Pf construction uses the theorem I of two letter clauses contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TheoremIOfTwoLetterClausesContraction.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TheoremIOfTwoLetterClausesContraction.lean#L15-L21

import Definitions.hex_81.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity
import Definitions.hex_ac.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfWtPQCast
import Definitions.hex_3f.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudA
import Definitions.hex_86.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudB
import Definitions.hex_a7.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudC
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_cb.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TheoremIOfTwoLetterClausesContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.theorem_I_of_two_letter_clauses_contraction (D : Formalism.BasicNotions.D7) (h1 : ExplicitMapInjective) (h2 : ExplicitMapOntoTwoLetters) (h5 : TwoLetterLatticeGaussInverse) (hQ : ContractionStandardLattice) : SecondPartClosed D := by sorry
