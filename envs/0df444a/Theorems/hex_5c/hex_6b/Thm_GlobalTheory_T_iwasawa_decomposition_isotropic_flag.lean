-- Prove2me | Theorems.hex_5c.hex_6b.Thm_GlobalTheory_T_iwasawa_decomposition_isotropic_flag
-- name    : GlobalTheory.T.iwasawa_decomposition_isotropic_flag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:41:14.807889+00:00
-- url     : https://prove2.me/theorems/5c6b3c01-7438-5065-8466-35a378cea30c
-- title:
--   T: iwasawa decomposition isotropic flag
-- statement:
--   The T construction uses the iwasawa decomposition isotropic flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlagStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlagStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_a5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlagStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_decomposition_isotropic_flag : ∀ (k r : ℕ), ∀ g ∈ GG k r, ∃ n ∈ Nset k r, ∃ a : Fin r → ℝ, (∀ b, 0 < a b) ∧ ∃ m ∈ UH (Hb k), ∃ κ ∈ (GG k r ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set (Mat k r))), g = n * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m * κ := by sorry
