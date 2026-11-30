-- Prove2me | Theorems.hex_cb.hex_97.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restRank_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restRank_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:03.391759+00:00
-- url     : https://prove2.me/theorems/cb97edfc-1c7a-57cd-bb80-524bf616a41a
-- title:
--   Pf: rest Rank of
-- statement:
--   The Pf construction uses the rest Rank of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/Coarse.lean#L128-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/Coarse.lean#L128-L160

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.restRank_of (C₀ Crk : ℝ) (h1 : DiscriminantNonzeroModUniformiser) (h5 : GeneratorModuloUniformiser C₀) (hc : RestCount C₀ Crk) : RestRank C₀ Crk := by sorry
