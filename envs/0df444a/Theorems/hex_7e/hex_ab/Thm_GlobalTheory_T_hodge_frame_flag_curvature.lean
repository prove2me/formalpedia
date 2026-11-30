-- Prove2me | Theorems.hex_7e.hex_ab.Thm_GlobalTheory_T_hodge_frame_flag_curvature
-- name    : GlobalTheory.T.hodge_frame_flag_curvature
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:07.584763+00:00
-- url     : https://prove2.me/theorems/7eab880f-ad2a-5181-8021-73cd76ea62d2
-- title:
--   T: hodge frame flag curvature
-- statement:
--   The T construction uses the hodge frame flag curvature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvatureStatement.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvatureStatement.lean#L9-L27

import Mathlib
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvatureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodge_frame_flag_curvature : GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms.SubQuotCurvature →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (p q : ℕ) (U : Set (ι → ℂ))
    (ψ : (ι → ℂ) → Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ) (a b : ℝ) (Y : Set E) (π : E → ι → ℂ)
    (AW eW : E → Matrix (Fin p) (Fin p) ℂ) (Aω eω : E → Matrix (Fin q) (Fin q) ℂ),
    IsHodgeFrame U ψ → 0 < a → 0 < b → IsFlagFamily Y U π AW → IsFlagFamily Y U π Aω →
    IsUnitaryFlagFrame Y (fun x => (a : ℂ) • quotGram (ψ x)) π AW eW →
    IsUnitaryFlagFrame Y (fun x => (b : ℂ) • -subGram (ψ x)) π Aω eω →
    ∀ y ∈ Y, ∀ lam : Fin (p + q) → ℝ, Antitone lam → ∀ ξ,
      0 ≤ diagVal (horizForm (fun x => (a : ℂ) • quotGram (ψ x)) π eW
            (fun i => lam (Fin.castAdd q i)) y) ξ +
          diagVal (horizForm (fun x => (b : ℂ) • -subGram (ψ x)) π eω
            (fun i => lam (Fin.natAdd p i)) y) ξ ∧
      (StrictAnti lam → secondForm ψ (π y) (fderiv ℂ π y ξ) ≠ 0 →
        0 < diagVal (horizForm (fun x => (a : ℂ) • quotGram (ψ x)) π eW
            (fun i => lam (Fin.castAdd q i)) y) ξ +
          diagVal (horizForm (fun x => (b : ℂ) • -subGram (ψ x)) π eω
            (fun i => lam (Fin.natAdd p i)) y) ξ) := by sorry
