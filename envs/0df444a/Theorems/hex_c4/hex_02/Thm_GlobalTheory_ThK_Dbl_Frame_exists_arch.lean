-- Prove2me | Theorems.hex_c4.hex_02.Thm_GlobalTheory_ThK_Dbl_Frame_exists_arch
-- name    : GlobalTheory.ThK.Dbl.Frame.exists_arch
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:52:52.031317+00:00
-- url     : https://prove2.me/theorems/c402c8ad-ec13-593f-a422-b96371a33d7d
-- title:
--   Frame: exists arch
-- statement:
--   The Frame construction uses the exists arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L97-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L97-L150

import Mathlib
import Definitions.hex_1a.hex_d6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtArch
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_81.hex_c2.Thm_GlobalTheory_ThK_Dbl_Hgt_exists_arch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix

theorem GlobalTheory.ThK.Dbl.Frame.exists_arch {n : ℕ} {J θ : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hc : star c * c = 1) (hM : (c • J)ᴴ = c • J) (hd : IsUnit (c • J))
    (h : IsCartan (c • J) θ) : ∃ g : GL (Fin n) ℂ, ∀ T : GL (Fin n) ℂ, g.1ᵀ * J * g.1.map star * T.1.map star = 1 →
      ∀ x : GL (Fin n ⊕ Fin n) ℂ, x.1ᵀ * dbl J * x.1.map star = dbl J →
        (((two g * wit 2⁻¹ T)⁻¹ * x * (two g * wit 2⁻¹ T)).1 * ((two g * wit 2⁻¹ T)⁻¹ * x * (two g * wit 2⁻¹ T)).1ᴴ = 1 ↔
          Commute x.1 (fromBlocks θ 0 0 (-θ))) := by sorry
