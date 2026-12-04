-- Prove2me | Theorems.hex_56.hex_ca.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_rk_le_rq_add
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.rk_le_rq_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:29.214569+00:00
-- url     : https://prove2.me/theorems/56cacb54-4a51-5874-b9be-e39127588d8a
-- title:
--   Inh: rk le rq add
-- statement:
--   The Inh construction uses the rk le rq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L78-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L78-L92

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.rk_le_rq_add {large₂ : SizeData₂ D} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData X ka wL wF) {S : Scal B}
    {CRm : ℝ} {T : ℕ} {c Ch Ah : ℝ} (hLat : LatAt B j ka) (hQ : G.TiedQ large₂ S CRm T c Ch Ah) :
    X.rk ka (B.Mlat j ka) ≤ G.rq + finrank B.KO (WeightFamilies.MggK B CRm T c j ka) := by sorry
