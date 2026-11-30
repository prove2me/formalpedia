-- Prove2me | Theorems.hex_58.hex_7a.Thm_GlobalTheory_Dec_IwKC_lo_mul
-- name    : GlobalTheory.Dec.IwKC.lo_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:25.690963+00:00
-- url     : https://prove2.me/theorems/587a3ff3-350e-5bd8-8fb1-2a6dd388f1ca
-- title:
--   Iw KC: lo mul
-- statement:
--   The Iw KC construction uses the lo mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L30-L36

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

theorem GlobalTheory.Dec.IwKC.lo_mul {a b : Matrix (Fin n) (Fin n) ℂ} (ha : IsLo a) (hb : IsLo b) : IsLo (a * b) := by sorry
