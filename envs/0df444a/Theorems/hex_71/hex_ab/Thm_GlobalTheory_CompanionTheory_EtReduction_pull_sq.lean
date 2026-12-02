-- Prove2me | Theorems.hex_71.hex_ab.Thm_GlobalTheory_CompanionTheory_EtReduction_pull_sq
-- name    : GlobalTheory.CompanionTheory.EtReduction.pull_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:42.673298+00:00
-- url     : https://prove2.me/theorems/71ab5d96-43a1-5548-ad66-cc6d55595c74
-- title:
--   Et Reduction: pull sq
-- statement:
--   The Et Reduction construction uses the pull sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean#L18-L24

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDivPowSucc
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtReduction
universe w u v
variable {R R₁ R₂ R₃ : Type} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₃] {C : Type u} [Category.{v} C]

theorem GlobalTheory.CompanionTheory.EtReduction.pull_sq {F : C ⥤ ModuleCat.{w} R} {F₁ : C ⥤ ModuleCat.{w} R₁} {F₂ : C ⥤ ModuleCat.{w} R₂} {F₃ : C ⥤ ModuleCat.{w} R₃}
    {σ₁ : R →+* R₁} {σ₂ : R₁ →+* R₃} {σ₃ : R →+* R₂} {σ₄ : R₂ →+* R₃}
    (a : Mor F F₁ σ₁) (b : Mor F₁ F₃ σ₂) (c : Mor F F₂ σ₃) (e : Mor F₂ F₃ σ₄) (n : ℕ)
    (h : ∀ z, b.pullC n (a.pullC n z) = e.pullC n (c.pullC n z)) (x : CH.H F n) :
    b.pull n (a.pull n x) = e.pull n (c.pull n x) := by sorry
