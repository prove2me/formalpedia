-- Prove2me | Theorems.hex_58.hex_a3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_iterated_weight_at_vanishingOrder
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.iterated_weight_at_vanishingOrder
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:02:04.191991+00:00
-- url     : https://prove2.me/theorems/58a337d8-5cd7-5fed-8527-b683436e7e1a
-- title:
--   Etale Weight Gaps: iterated weight at vanishing Order
-- statement:
--   The Etale Weight Gaps construction uses the iterated weight at vanishing Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L276-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L276-L292

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.iterated_weight_at_vanishingOrder (X : PJ D B P j) (wL wF : WeightFamilies.Wt D j) (T : ℕ) (hDT : WeightFamilies.dimY D j ≤ T) :
    SizeBoundsAlt.wtIter wadd wL (X.wF0 wL wF) (a0 D j T) = addL wF wL T := by sorry
