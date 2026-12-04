-- Prove2me | Theorems.hex_4f.hex_9d.Thm_GlobalTheory_CompanionTheory_KunAffP_glue_abs
-- name    : GlobalTheory.CompanionTheory.KunAffP.glue_abs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:01:06.160152+00:00
-- url     : https://prove2.me/theorems/4f9d6d0b-978c-5279-98c2-b46dd57ea81d
-- title:
--   Kun Aff P: glue abs
-- statement:
--   The Kun Aff P construction uses the glue abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L23-L38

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

theorem GlobalTheory.CompanionTheory.KunAffP.glue_abs {c : ℕ} {MA : Fin (c + 1) → Type u₁} {MB : Fin (c + 1) → Type u₂} {HA : Fin (c + 1) → Type u₃}
    {HB : Fin (c + 1) → Type u₄} {H : Type u₅} [∀ a, AddCommGroup (MA a)] [∀ a, Module K (MA a)]
    [∀ a, AddCommGroup (MB a)] [∀ a, Module K (MB a)] [∀ a, AddCommGroup (HA a)] [∀ a, Module K (HA a)]
    [∀ a, AddCommGroup (HB a)] [∀ a, Module K (HB a)] [AddCommGroup H] [Module K H]
    (EA : ∀ a, MA a ≃ₗ[K] HA a) (EB : ∀ a, MB a ≃ₗ[K] HB a)
    (E : (∀ a, TensorProduct K (MA a) (MB a)) ≃ₗ[K] H) :
    ∃ e : (∀ a, TensorProduct K (HA a) (HB a)) ≃ₗ[K] H,
      ∀ a ω η, e (Pi.single a (EA a ω ⊗ₜ EB a η)) = E (Pi.single a (ω ⊗ₜ η)) := by sorry
