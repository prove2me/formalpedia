-- Prove2me | Theorems.hex_9a.hex_52.Thm_CompanionTheory_D_gk_RF_second_order_exp_conj
-- name    : CompanionTheory.D.gk.RF.second_order_exp_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:21:48.856095+00:00
-- url     : https://prove2.me/theorems/9a523310-e288-4a54-917a-403ba458c242
-- title:
--   RF: second order exp conj
-- statement:
--   The RF construction uses the second order exp conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L51-L56

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable {n : ℕ} {ε : Fin n → Bool}

theorem CompanionTheory.D.gk.RF.second_order_exp_conj (g : Formalism.REAL.UJ ε) (X : Matrix (Fin n) (Fin n) ℂ) :
    uMat g⁻¹ * ex2 X * uMat g = ex2 (uMat g⁻¹ * X * uMat g) := by sorry
