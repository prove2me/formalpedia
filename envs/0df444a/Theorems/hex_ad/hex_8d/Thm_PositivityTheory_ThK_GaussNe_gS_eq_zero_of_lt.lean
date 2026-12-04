-- Prove2me | Theorems.hex_ad.hex_8d.Thm_PositivityTheory_ThK_GaussNe_gS_eq_zero_of_lt
-- name    : PositivityTheory.ThK.GaussNe.gS_eq_zero_of_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:06:51.465741+00:00
-- url     : https://prove2.me/theorems/ad8dbe63-8c8a-531c-850a-97745eadc93a
-- title:
--   Gauss Ne: g S eq zero of lt
-- statement:
--   The Gauss Ne construction uses the g S eq zero of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/FacNeGauss.lean#L168-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/FacNeGauss.lean#L168-L222

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_70.hex_4c.Def_Development_WeilBound_ThetaLifts_WeilDomination_FacNeGauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Topology
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitFlip
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.GaussNe
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψl : k → ℂ} (hadd : ∀ x y, ψl (x + y) = ψl x * ψl y) (hO : ∀ x : k, valuation k x ≤ 1 → ψl x = 1)
  {ϖ : kˣ} (hϖ : IsUnif ϖ) {c : ℕ} (hc1 : 1 ≤ c) {ν : kˣ →* ℂˣ} (hc : CondLE ϖ c ν)
include hadd hO hc
open Classical

theorem PositivityTheory.ThK.GaussNe.gS_eq_zero_of_lt (hmin : ∃ u ∈ unitCong (ϖ ^ (c - 1)), ν u ≠ 1) (x : k) (hx : valuation k x < 1) :
    gS ψl ν hϖ hc1 x = 0 := by sorry
