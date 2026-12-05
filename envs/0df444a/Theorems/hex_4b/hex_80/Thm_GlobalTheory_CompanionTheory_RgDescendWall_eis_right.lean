-- Prove2me | Theorems.hex_4b.hex_80.Thm_GlobalTheory_CompanionTheory_RgDescendWall_eis_right
-- name    : GlobalTheory.CompanionTheory.RgDescendWall.eis_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:05:36.308017+00:00
-- url     : https://prove2.me/theorems/4b80bc87-b234-5434-a7b5-0e799e1ed71c
-- title:
--   Rg Descend Wall: eis right
-- statement:
--   The Rg Descend Wall construction uses the eis right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L138-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L138-L148

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_CompanionTheory_RgTransfer_cj_apply
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_CompanionTheory_RgTransfer_ht_left
import Theorems.hex_21.hex_b0.Thm_GlobalTheory_CompanionTheory_RgTransfer_leftGood_comp
import Theorems.hex_2a.hex_4a.Thm_GlobalTheory_CompanionTheory_RgTransfer_sec_left
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law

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

theorem GlobalTheory.CompanionTheory.RgDescendWall.eis_right (hi : Iwa P K) {ρ : K →* (W →L[ℂ] W)} (law : Law K P c ρ) {w : W}
    (hw : w ∈ secSp K P c ρ) {Λ : G → ℂ} (hr : ∀ g, ∀ k ∈ K, Λ (g * k) = Λ g) (g : G) (k : K) :
    eis Γ K P c ρ Λ (g * k) w = ρ k⁻¹ (eis Γ K P c ρ Λ g w) := by sorry
