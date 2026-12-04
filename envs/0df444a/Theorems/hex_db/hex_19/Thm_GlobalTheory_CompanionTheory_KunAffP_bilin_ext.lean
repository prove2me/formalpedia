-- Prove2me | Theorems.hex_db.hex_19.Thm_GlobalTheory_CompanionTheory_KunAffP_bilin_ext
-- name    : GlobalTheory.CompanionTheory.KunAffP.bilin_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:00:56.052156+00:00
-- url     : https://prove2.me/theorems/db19640c-17ce-5ae1-bc4e-6b64321fb900
-- title:
--   Kun Aff P: bilin ext
-- statement:
--   The Kun Aff P construction uses the bilin ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L40-L50

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.KunAffP.bilin_ext {M N A B H : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup H] [Module K H]
    (f : M →ₗ[K] A) (g : N →ₗ[K] B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (s : Set M) (t : Set N) (hs : Submodule.span K s = ⊤) (ht : Submodule.span K t = ⊤)
    (b₁ b₂ : A →ₗ[K] B →ₗ[K] H) (h : ∀ x ∈ s, ∀ y ∈ t, b₁ (f x) (g y) = b₂ (f x) (g y)) : b₁ = b₂ := by sorry
