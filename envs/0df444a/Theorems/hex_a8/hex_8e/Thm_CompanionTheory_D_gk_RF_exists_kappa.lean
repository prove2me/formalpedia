-- Prove2me | Theorems.hex_a8.hex_8e.Thm_CompanionTheory_D_gk_RF_exists_kappa
-- name    : CompanionTheory.D.gk.RF.exists_kappa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:17:33.746682+00:00
-- url     : https://prove2.me/theorems/a88eed16-af93-512e-bb10-ed8320b5a1e2
-- title:
--   RF: exists kappa
-- statement:
--   The RF construction uses the exists kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L315-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L315-L325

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
variable (I : AutInst)

theorem CompanionTheory.D.gk.RF.exists_kappa {U : Set I.Ginf} (hU : U ∈ 𝓝 (1 : I.Ginf)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ g : I.Ginf, (∀ v i j, ‖(uMat (g v) - 1) i j‖ ≤ κ) → g ∈ U := by sorry
