-- Prove2me | Theorems.hex_4d.hex_da.Thm_GlobalTheory_CompanionTheory_SaGen_NormOneField_exists_imag
-- name    : GlobalTheory.CompanionTheory.SaGen.NormOneField.exists_imag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:16:32.88713+00:00
-- url     : https://prove2.me/theorems/4ddaa97d-bdcd-5bc0-9a3b-f0bb9b9d7599
-- title:
--   Norm One Field: exists imag
-- statement:
--   The Norm One Field construction uses the exists imag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfField.lean#L66-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfField.lean#L66-L82

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2d.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NormOneField

theorem GlobalTheory.CompanionTheory.SaGen.NormOneField.exists_imag {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) : ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ := by sorry
