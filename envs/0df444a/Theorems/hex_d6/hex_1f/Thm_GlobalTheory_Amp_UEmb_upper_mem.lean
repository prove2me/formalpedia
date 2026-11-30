-- Prove2me | Theorems.hex_d6.hex_1f.Thm_GlobalTheory_Amp_UEmb_upper_mem
-- name    : GlobalTheory.Amp.UEmb.upper_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:10:34.252939+00:00
-- url     : https://prove2.me/theorems/d61fbb31-1a3e-4d4e-a4df-0f6dcde6c263
-- title:
--   UEmb: upper mem
-- statement:
--   The UEmb construction uses the upper mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicLeviEmbeddingHomomorphismProperties.lean#L334-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicLeviEmbeddingHomomorphismProperties.lean#L334-L356

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.UEmb
variable {k r : ℕ} (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))

theorem GlobalTheory.Amp.UEmb.upper_mem (x : UT r → ℂ) : uEmb k r (upper x) ∈ Nset k r := by sorry
