-- Prove2me | Theorems.hex_74.hex_69.Thm_CompanionTheory_D_gk_RF_conj_xw
-- name    : CompanionTheory.D.gk.RF.conj_xw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:17:18.98092+00:00
-- url     : https://prove2.me/theorems/74690797-007b-545f-b158-100acad96c89
-- title:
--   RF: conj xw
-- statement:
--   The RF construction uses the conj xw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L44-L49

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

theorem CompanionTheory.D.gk.RF.conj_xw (g : Formalism.REAL.UJ ε) (w b : Fin n → ℂ) :
    uMat g⁻¹ * xw (Formalism.REAL.Jm ε) w b * uMat g = xw (Formalism.REAL.Jm ε) (uMat g⁻¹ *ᵥ w) (uMat g⁻¹ *ᵥ b) := by sorry
