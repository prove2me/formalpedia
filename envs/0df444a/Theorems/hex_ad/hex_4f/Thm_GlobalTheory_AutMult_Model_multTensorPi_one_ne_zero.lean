-- Prove2me | Theorems.hex_ad.hex_4f.Thm_GlobalTheory_AutMult_Model_multTensorPi_one_ne_zero
-- name    : GlobalTheory.AutMult.Model.multTensorPi_one_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:00:35.857185+00:00
-- url     : https://prove2.me/theorems/ad4f20cf-8fac-51fc-bdcd-8b0ee93272d4
-- title:
--   Model: mult Tensor Pi one ne zero
-- statement:
--   The Model construction uses the mult Tensor Pi one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean#L120-L130

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model

theorem GlobalTheory.AutMult.Model.multTensorPi_one_ne_zero {ι G G₁ K : Type} {Γ : ι → Type} [Fintype ι] [DecidableEq ι] [Group G] [Group G₁]
    [∀ i, Group (Γ i)] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (j : G₁ →* G) (e : ∀ i, Γ i →* G)
    {ρ : G →* (K →L[ℂ] K)} {U : Submodule ℂ K} {F : K} (hd : F ∈ U) (hR : ∀ g, ρ g F = F) (h0 : F ≠ 0) :
    multTensorPi (Hs := fun _ => ℂ) j e (Representation.trivial ℂ G₁ ℂ) (fun _ => charRep 1) ρ U ≠ 0 := by sorry
