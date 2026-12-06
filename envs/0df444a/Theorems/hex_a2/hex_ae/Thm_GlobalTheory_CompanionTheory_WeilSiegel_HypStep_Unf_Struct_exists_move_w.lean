-- Prove2me | Theorems.hex_a2.hex_ae.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_move_w
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.exists_move_w
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:59:25.329622+00:00
-- url     : https://prove2.me/theorems/a2ae775c-b09b-5464-861d-0b999619c4fb
-- title:
--   Struct: exists move w
-- statement:
--   The Struct construction uses the exists move w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabiliserSplittingAdelic.lean#L62-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabiliserSplittingAdelic.lean#L62-L83

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabiliserSplittingAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {R σ J}

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.exists_move_w [CharZero E] (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j)
    {C : Set (R ⊗[F] E)} (hCc : ∀ a, ∃ α : E, a - inclR R α ∈ C)
    (w : Fin M → R ⊗[F] E) (z : R ⊗[F] E) (hz : z + sigR R σ z + hv (sigR R σ) (JR R J) w w = 0) :
    ∃ γ ∈ ratP R σ J, γ ∈ (piR R σ J).ker ∧ ∃ (w₁ : Fin M → R ⊗[F] E) (z₁ : R ⊗[F] E)
      (hz₁ : z₁ + sigR R σ z₁ + hv (sigR R σ) (JR R J) w₁ w₁ = 0),
      γ * nP hσ hJ w z hz = nP hσ hJ w₁ z₁ hz₁ ∧ ∀ i, w₁ i ∈ C := by sorry
