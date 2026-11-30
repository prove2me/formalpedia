-- Prove2me | Theorems.hex_bb.hex_21.Thm_Formalism_MainNotions_G_symbolGeneratorData_generator_pair_conditions_of_admitted
-- name    : Formalism.MainNotions.G.symbolGeneratorData.generator_pair_conditions_of_admitted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:37:30.068275+00:00
-- url     : https://prove2.me/theorems/bb210b7e-0147-5dc8-99f2-786edf77dc39
-- title:
--   symbol Generator Data: generator pair conditions of admitted
-- statement:
--   The symbol Generator Data construction uses the generator pair conditions of admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L136-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L136-L222

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.symbolGeneratorData.generator_pair_conditions_of_admitted (D : Formalism.BasicNotions.D7) (hA3 : Formalism.MainNotions.SourceCleaning.StandardMonomialSpanBis D) (hB1 : Formalism.MainNotions.SourceCleaning.PathPairCorrespondence D) : GeneratorSpanInclusion := by sorry
