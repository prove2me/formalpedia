-- Prove2me | Theorems.hex_6d.hex_90.Thm_GlobalTheory_CompanionTheory_KeyAsm_exists_section
-- name    : GlobalTheory.CompanionTheory.KeyAsm.exists_section
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:03:41.508258+00:00
-- url     : https://prove2.me/theorems/6d90e999-245c-57cd-9844-d11f17de1ab1
-- title:
--   Key Asm: exists section
-- statement:
--   The Key Asm construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L236-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L236-L296

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool}
variable {lam : Fin n → ℝ} {T : KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}

theorem GlobalTheory.CompanionTheory.KeyAsm.exists_section (hSec : EquivSection) (hRho : RhoRep) (hAct : ActEquiv) (hEx : Exhaust)
    (hP : IsPsiFor ε lam T Ψ) (S : Submodule ℂ (L2 ε)) [FiniteDimensional ℂ S] [S.HasOrthogonalProjection]
    (hle : S ≤ Hlam ε Ψ T.w) (hK : Formalism.MainNotions.S.IsKStableOn ε (rreg ε) S) :
    ∃ (m : ℕ) (s : S →ₗ[ℂ] AS T m), (∀ y, S.orthogonalProjectionOnto (actL T Ψ (s y)) = y) ∧
      ∀ k y, s (sigS S hK k y) = rhoA T m k (s y) := by sorry
