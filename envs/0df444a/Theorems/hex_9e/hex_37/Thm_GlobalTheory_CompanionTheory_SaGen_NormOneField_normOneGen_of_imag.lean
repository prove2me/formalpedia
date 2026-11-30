-- Prove2me | Theorems.hex_9e.hex_37.Thm_GlobalTheory_CompanionTheory_SaGen_NormOneField_normOneGen_of_imag
-- name    : GlobalTheory.CompanionTheory.SaGen.NormOneField.normOneGen_of_imag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:16:19.090571+00:00
-- url     : https://prove2.me/theorems/9e3780c8-d44a-539f-8d42-4f994d45a738
-- title:
--   Norm One Field: norm One Gen of imag
-- statement:
--   The Norm One Field construction uses the norm One Gen of imag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfField.lean#L13-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfField.lean#L13-L64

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
open Polynomial

theorem GlobalTheory.CompanionTheory.SaGen.NormOneField.normOneGen_of_imag {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (hinv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1) (c : R →+* R) (θ : R) (hθ : θ ≠ 0) (hc : c θ = -θ) :
    NormOneGen c := by sorry
