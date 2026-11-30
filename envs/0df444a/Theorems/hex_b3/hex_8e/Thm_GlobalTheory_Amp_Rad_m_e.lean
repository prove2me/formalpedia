-- Prove2me | Theorems.hex_b3.hex_8e.Thm_GlobalTheory_Amp_Rad_m_e
-- name    : GlobalTheory.Amp.Rad.m_e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:06:34.995097+00:00
-- url     : https://prove2.me/theorems/b38ec552-2a83-4306-b4e2-94a86ce621db
-- title:
--   Rad: m e
-- statement:
--   The Rad construction uses the m e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L160-L162

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Rad
variable {k r : ℕ}
variable (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (i j : Fin (k + 1))
variable (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

theorem GlobalTheory.Amp.Rad.m_e (x : Fin (2 * r + k + 1)) : mEmb k r m (eI k r a) x = if eI k r a = x then 1 else 0 := by sorry
