-- Prove2me | Theorems.hex_d9.hex_8f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_PPv_pos_of_PolyDom
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.PPv_pos_of_PolyDom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:38:12.120368+00:00
-- url     : https://prove2.me/theorems/d98f8e16-e21a-55f2-b320-babd81109504
-- title:
--   Etale Weight Gaps: PPv pos of Poly Dom
-- statement:
--   The Etale Weight Gaps construction uses the PPv pos of Poly Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L185-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L185-L189

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.PPv_pos_of_PolyDom {large₂ : SizeData₂ D} {K : KAdm} {H : KHyp} {C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd : ℝ} {ka : WeightFamilies.Wt D j}
    (h : PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka) : 0 < WeightFamilies.PPv D large₂ C2 A2 := by sorry
