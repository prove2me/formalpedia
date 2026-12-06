-- Prove2me | Theorems.hex_a4.hex_41.Thm_GlobalTheory_CompanionTheory_RgDescendWall_wall_desc
-- name    : GlobalTheory.CompanionTheory.RgDescendWall.wall_desc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:06:17.879126+00:00
-- url     : https://prove2.me/theorems/a4413da4-7e7e-5559-ba0b-048ad33aa716
-- title:
--   Rg Descend Wall: wall desc
-- statement:
--   The Rg Descend Wall construction uses the wall desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L292-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L292-L386

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_CompanionTheory_RgTransfer_cj_apply
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_CompanionTheory_RgTransfer_ht_left
import Theorems.hex_21.hex_b0.Thm_GlobalTheory_CompanionTheory_RgTransfer_leftGood_comp
import Theorems.hex_2a.hex_4a.Thm_GlobalTheory_CompanionTheory_RgTransfer_sec_left
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp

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
variable {η η' β : G → ℝ}

theorem GlobalTheory.CompanionTheory.RgDescendWall.wall_desc [IsTopologicalGroup G] [LocallyCompactSpace G] [FiniteDimensional ℂ W]
    (hK : IsCompact (K : Set G)) {ρ : K →* (W →L[ℂ] W)} (hρ : Continuous ρ) (hKK : K₁ ≤ K.comap j)
    (hΓ : Γ₁.map j = Γ) {s : P → G₁} (hsc : Continuous s) (hjs : ∀ p, j (s p) = p)
    (hi₁ : Iwa (P.comap j) K₁) (hpar : IsPar Γ K P c) (hη : IsHt Γ K P η) (hη' : IsHt Γ K P η')
    (hβ : IsHt Γ K P β) (law : Law K P c ρ) (law₁ : Law K₁ (P.comap j) (c ∘ j) (ρ.comp (kj j hKK)))
    (hLe : secSp K P c ρ = secSp K₁ (P.comap j) (c ∘ j) (ρ.comp (kj j hKK)))
    {R : ℝ} {D : ℂ → ℂ}
    {Op : ℂ → (secSp K₁ (P.comap j) (c ∘ j) (ρ.comp (kj j hKK)) →L[ℂ]
      secSp K₁ (P.comap j) (c ∘ j) (ρ.comp (kj j hKK)))}
    {H₁ : ℂ → G₁ → (secSp K₁ (P.comap j) (c ∘ j) (ρ.comp (kj j hKK)) →L[ℂ] W)}
    (hw : Wall Γ₁ K₁ (P.comap j) (P.comap j) (c ∘ j) (η ∘ j) (η' ∘ j) (β ∘ j) (ρ.comp (kj j hKK))
      (secSp K₁ (P.comap j) (c ∘ j) (ρ.comp (kj j hKK))) R D Op H₁) :
    Wall Γ K P P c η η' β ρ (secSp K P c ρ) R D (fun z => cj (eL hLe) (eL hLe) (Op z))
      (fun z => hD hpar.iwa ρ s fun x => (H₁ z x).comp (eC hLe)) := by sorry
