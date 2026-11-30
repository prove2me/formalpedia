-- Prove2me | Theorems.hex_cb.hex_ad.Thm_GlobalTheory_Amp_Iwa_exists_half
-- name    : GlobalTheory.Amp.Iwa.exists_half
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:15:08.820081+00:00
-- url     : https://prove2.me/theorems/cbad43e0-1c67-53f7-8afe-0a37745f4e48
-- title:
--   Iwa: exists half
-- statement:
--   The Iwa construction uses the exists half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlag.lean#L44-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlag.lean#L44-L82

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Iwa
open Rad
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type} [Fintype ι]
  [DecidableEq ι]

theorem GlobalTheory.Amp.Iwa.exists_half (H : E →ₗ[ℂ] E) (hH : ∀ x, H (H x) = x) (hadj : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y))
    (c u : ι → E) (hc : Orthonormal ℂ c) (hu : Orthonormal ℂ u)
    (hci : ∀ a b, inner ℂ (c a) (H (c b)) = 0) (hui : ∀ a b, inner ℂ (u a) (H (u b)) = 0) :
    ∃ U : E →ₗ[ℂ] E, (∀ x, H (U x) = U x) ∧ (∀ x, U (H x) = U x) ∧
      (∀ x y, inner ℂ (U x) (U y) = inner ℂ (x + H x) (y + H y)) ∧ ∀ a, U (c a) = u a + H (u a) := by sorry
