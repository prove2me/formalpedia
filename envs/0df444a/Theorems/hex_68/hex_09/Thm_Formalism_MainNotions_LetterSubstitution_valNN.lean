-- Prove2me | Theorems.hex_68.hex_09.Thm_Formalism_MainNotions_LetterSubstitution_valNN
-- name    : Formalism.MainNotions.LetterSubstitution.valNN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:31:15.572014+00:00
-- url     : https://prove2.me/theorems/6809fd76-abb9-5d06-9948-e9c6239a0b8a
-- title:
--   Letter Substitution: val NN
-- statement:
--   The Letter Substitution construction uses the val NN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/GeZSum.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/GeZSum.lean#L14-L36

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_44.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LowestWeightCNonpos
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_c5.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_GeZSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks

theorem Formalism.MainNotions.LetterSubstitution.valNN : ValNN := by sorry
