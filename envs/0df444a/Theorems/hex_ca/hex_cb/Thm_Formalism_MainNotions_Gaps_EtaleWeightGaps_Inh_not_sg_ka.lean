-- Prove2me | Theorems.hex_ca.hex_cb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_not_sg_ka
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.not_sg_ka
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:45:51.530259+00:00
-- url     : https://prove2.me/theorems/cacbab4d-e312-5f66-a75f-33236acfeda1
-- title:
--   Inh: not sg ka
-- statement:
--   The Inh construction uses the not sg ka property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L806-L813
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L806-L813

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} (τ0 : D.what₂.Tau) {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.not_sg_ka (hn : ka.n = nP + T * nW) (hL : wL.n = nW) (hF : wF.n = nP)
    (haP : (wF.aP τ0 (lastP D j) : ℤ) = ka.aP τ0 (lastP D j) - T * wL.aP τ0 (lastP D j))
    (hs : (wL.aP τ0 (lastP D j) : ℤ) * wF.n < (wL.n : ℤ) * wF.aP τ0 (lastP D j)) :
    ¬ SgOf τ0 (wL.aP τ0 (lastP D j)) wL.n j ka := by sorry
