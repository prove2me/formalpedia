-- Prove2me | Theorems.hex_88.hex_1f.Thm_GlobalTheory_LatJet_An_Chain_iteratedFDeriv_comp_congr
-- name    : GlobalTheory.LatJet.An.Chain.iteratedFDeriv_comp_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:37:19.572925+00:00
-- url     : https://prove2.me/theorems/881f5097-91ce-5edf-a45c-d778932ea87e
-- title:
--   Chain: iterated FDeriv comp congr
-- statement:
--   The Chain construction uses the iterated FDeriv comp congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivCompCongr.lean#L81-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivCompCongr.lean#L81-L92

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivCompCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical Topology ContDiff
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.Chain
variable {I : Type} [Fintype I]

theorem GlobalTheory.LatJet.An.Chain.iteratedFDeriv_comp_congr {g : (I → ℂ) → ℂ} {f₁ f₂ : (I → ℂ) → I → ℂ}
    (hg : ContDiffAt ℂ ω g 0) (h₁ : ContDiffAt ℂ ω f₁ 0) (h₂ : ContDiffAt ℂ ω f₂ 0)
    (e₁ : f₁ 0 = 0) (e₂ : f₂ 0 = 0) (N : ℕ)
    (h : ∀ k ≤ N, iteratedFDeriv ℂ k f₁ 0 = iteratedFDeriv ℂ k f₂ 0) :
    ∀ k ≤ N, iteratedFDeriv ℂ k (g ∘ f₁) 0 = iteratedFDeriv ℂ k (g ∘ f₂) 0 := by sorry
