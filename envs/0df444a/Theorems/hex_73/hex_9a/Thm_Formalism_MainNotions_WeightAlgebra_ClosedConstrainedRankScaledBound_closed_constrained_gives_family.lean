-- Prove2me | Theorems.hex_73.hex_9a.Thm_Formalism_MainNotions_WeightAlgebra_ClosedConstrainedRankScaledBound_closed_constrained_gives_family
-- name    : Formalism.MainNotions.WeightAlgebra.ClosedConstrainedRankScaledBound.closed_constrained_gives_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:09:30.457042+00:00
-- url     : https://prove2.me/theorems/739aab64-b72d-563f-b1b6-d48cee8587bc
-- title:
--   Closed Constrained Rank Scaled Bound: closed constrained gives family
-- statement:
--   The Closed Constrained Rank Scaled Bound construction uses the closed constrained gives family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L754-L763
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L754-L763

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem Formalism.MainNotions.WeightAlgebra.ClosedConstrainedRankScaledBound.closed_constrained_gives_family {𝒪 : ObjClass} {𝒞 : Formalism.MainNotions.FamClass} (h : ClosedConstrainedRankScaledBound 𝒪 𝒞) :
    Formalism.MainNotions.Closed 𝒞 (fun Fm CH => ∀ (K : KAdm) (H : KHyp) (Ch Ah Cq Aq : ℝ), TieC K H Ch Ah Cq Aq Fm.CP Fm.eP 7 →
      PeriodFamilyStatement 𝒪 K H Ch Ah Cq Aq Fm.CP Fm.eP 7 Fm CH) := by sorry
