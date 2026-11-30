-- Prove2me | Theorems.hex_a0.hex_6f.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_smul__14eb0ace5a8e
-- name    : P2M_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_smul__14eb0ace5a8e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:57:41.263859+00:00
-- url     : https://prove2.me/theorems/a06f623a-ce78-59cb-a606-5e9eaa2786c8
-- title:
--   P2 M Positivity Theory Rg Sw Abs St Vac lam smul  14eb0ace5a8e: P2 M Positivity Theory Rg Sw Abs St Vac lam smul  14eb0ace5a8e
-- statement:
--   The P2 M Positivity Theory Rg Sw Abs St Vac lam smul  14eb0ace5a8e construction uses the P2 M Positivity Theory Rg Sw Abs St Vac lam smul  14eb0ace5a8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L39-L46

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)

theorem P2M_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_smul__14eb0ace5a8e {l : (G → ℂ) → ℂ}
    (hlin : ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      (∀ γ ∈ Γ, ∀ g, F' (γ * g) = F' g) → l (a • F + F') = a * l F + l F') (a : ℂ) (F : G → ℂ) (hF : Continuous F)
    (hi : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) : l (fun g => a * F g) = a * l F := by sorry

alias «PositivityTheory».«Rg».«Sw».«AbsSt».«Vac».«lam_smul'» := P2M_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_smul__14eb0ace5a8e
