-- Prove2me | Theorems.hex_c0.hex_e3.Thm_GlobalTheory_Dec_IwKC_isUnit_iff_lo
-- name    : GlobalTheory.Dec.IwKC.isUnit_iff_lo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:20:26.736362+00:00
-- url     : https://prove2.me/theorems/c0e31979-4cbd-45b6-b524-c03baa963a1d
-- title:
--   Iw KC: is Unit iff lo
-- statement:
--   The Iw KC construction uses the is Unit iff lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L43-L46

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

theorem GlobalTheory.Dec.IwKC.isUnit_iff_lo {a : Matrix (Fin n) (Fin n) ℂ} (ha : IsLo a) : IsUnit a ↔ ∀ i, a i i ≠ 0 := by sorry
