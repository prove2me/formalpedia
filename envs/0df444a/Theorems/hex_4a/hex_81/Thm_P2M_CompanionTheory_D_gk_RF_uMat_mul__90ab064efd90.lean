-- Prove2me | Theorems.hex_4a.hex_81.Thm_P2M_CompanionTheory_D_gk_RF_uMat_mul__90ab064efd90
-- name    : P2M_CompanionTheory_D_gk_RF_uMat_mul__90ab064efd90
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:31.710964+00:00
-- url     : https://prove2.me/theorems/4a81e9df-4df6-57b7-bafd-f742d96f80fc
-- title:
--   P2 M Companion Theory D gk RF u Mat mul  90ab064efd90: P2 M Companion Theory D gk RF u Mat mul  90ab064efd90
-- statement:
--   The P2 M Companion Theory D gk RF u Mat mul  90ab064efd90 construction uses the P2 M Companion Theory D gk RF u Mat mul  90ab064efd90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L30-L30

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

theorem P2M_CompanionTheory_D_gk_RF_uMat_mul__90ab064efd90 (g h : Formalism.REAL.UJ ε) : uMat (g * h) = uMat g * uMat h := by sorry

alias «CompanionTheory».«D».«gk».«RF».«uMat_mul'» := P2M_CompanionTheory_D_gk_RF_uMat_mul__90ab064efd90
