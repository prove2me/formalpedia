-- Prove2me | Theorems.hex_9c.hex_a3.Thm_GlobalTheory_Dec_IwKC_lo_iff
-- name    : GlobalTheory.Dec.IwKC.lo_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:28:16.33703+00:00
-- url     : https://prove2.me/theorems/9ca3cc3c-3383-59bf-837c-0b1787b01de0
-- title:
--   Iw KC: lo iff
-- statement:
--   The Iw KC construction uses the lo iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L23-L28

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}

theorem GlobalTheory.Dec.IwKC.lo_iff {a : Matrix (Fin n) (Fin n) ℂ} : IsLo a ↔ a.IsLowerTriangular := by sorry
