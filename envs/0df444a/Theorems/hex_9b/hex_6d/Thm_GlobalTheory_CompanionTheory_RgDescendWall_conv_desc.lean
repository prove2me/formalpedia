-- Prove2me | Theorems.hex_9b.hex_6d.Thm_GlobalTheory_CompanionTheory_RgDescendWall_conv_desc
-- name    : GlobalTheory.CompanionTheory.RgDescendWall.conv_desc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:06:39.131836+00:00
-- url     : https://prove2.me/theorems/9b6d6768-7809-5bca-b3ef-f15de0bf0b4d
-- title:
--   Rg Descend Wall: conv desc
-- statement:
--   The Rg Descend Wall construction uses the conv desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L110-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L110-L121

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_CompanionTheory_RgTransfer_cj_apply
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_CompanionTheory_RgTransfer_ht_left
import Theorems.hex_21.hex_b0.Thm_GlobalTheory_CompanionTheory_RgTransfer_leftGood_comp
import Theorems.hex_2a.hex_4a.Thm_GlobalTheory_CompanionTheory_RgTransfer_sec_left
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory.CompanionTheory.RgTransfer (cj cj_apply leftGood_comp sec_left Law ht_left)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDescendWall
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
variable {Γ K P : Subgroup G} {Γ₁ K₁ : Subgroup G₁} {j : G₁ →* G} {c : G → ℂ}

theorem GlobalTheory.CompanionTheory.RgDescendWall.conv_desc (hΓ : Γ₁.map j = Γ) (hsurj : ∀ g, ∃ (x : G₁) (k : K), g = j x * k) {l : G → ℝ}
    {l₁ : G₁ → ℝ} (hl₁ : ∀ x, l₁ x = l (j x)) (hinv : ∀ γ ∈ Γ, γ ∈ P → ∀ x, l (γ * x) = l x)
    (hr : ∀ g, ∀ k ∈ K, l (g * k) = l g) (hc : Conv Γ₁ (P.comap j) l₁) : Conv Γ P l := by sorry
