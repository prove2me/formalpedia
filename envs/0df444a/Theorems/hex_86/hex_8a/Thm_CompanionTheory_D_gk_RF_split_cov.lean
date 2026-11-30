-- Prove2me | Theorems.hex_86.hex_8a.Thm_CompanionTheory_D_gk_RF_split_cov
-- name    : CompanionTheory.D.gk.RF.split_cov
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:15:24.16682+00:00
-- url     : https://prove2.me/theorems/868a5987-4c2c-590c-b18b-5fdb02dd11e6
-- title:
--   RF: split cov
-- statement:
--   The RF construction uses the split cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L218-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L218-L230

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

theorem CompanionTheory.D.gk.RF.split_cov {y : I.Ginf} {S : Submodule I.E (Fin I.n → I.E)} {ρ : ℝ} (h : Covers I y S ρ) {k : ℕ} (hk : k ≠ 0)
    {d : ℕ} (b : InfinitePlace I.F → Fin d → Fin I.n → ℂ) (hb : ∀ v i, b v i ∈ Wv I S v) :
    ∃ β : Fin d → Fin I.n → I.E, (∀ i, β i ∈ IntV I ∧ β i ∈ S) ∧
      ∀ v i, ‖uMat (y v)⁻¹ *ᵥ (b v i - (k : ℂ) • atV I v (β i))‖ ≤ k * ρ := by sorry
