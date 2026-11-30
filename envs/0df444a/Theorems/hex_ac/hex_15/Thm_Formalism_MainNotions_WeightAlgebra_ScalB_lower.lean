-- Prove2me | Theorems.hex_ac.hex_15.Thm_Formalism_MainNotions_WeightAlgebra_ScalB_lower
-- name    : Formalism.MainNotions.WeightAlgebra.ScalB.lower
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:22:45.158669+00:00
-- url     : https://prove2.me/theorems/ac15cf2a-a5fb-4fca-b5ff-f2fc59d783b8
-- title:
--   Scal B: lower
-- statement:
--   The Scal B construction uses the lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L372-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L372-L391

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
variable {j : ℕ}

theorem Formalism.MainNotions.WeightAlgebra.ScalB.lower {large₂ : SizeData₂ D} {X : PJ D B P j} {C1 A1 : ℝ} {S : Scal B} {ka wL wF : WeightFamilies.Wt D j} {T : ℕ}
    (h : ScalB large₂ X C1 A1 S ka wL wF T) (hq : 0 < qq D) (σ : B.KO →+* ℂ) :
    1 ≤ ‖σ (S.sW : B.KO)‖ ∧ (qq D : ℝ) ^ ((DF wL : ℝ) / 2) ≤ ‖σ (S.sW : B.KO)‖ := by sorry
