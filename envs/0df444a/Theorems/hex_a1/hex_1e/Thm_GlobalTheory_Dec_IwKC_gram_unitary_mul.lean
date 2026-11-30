-- Prove2me | Theorems.hex_a1.hex_1e.Thm_GlobalTheory_Dec_IwKC_gram_unitary_mul
-- name    : GlobalTheory.Dec.IwKC.gram_unitary_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:28:15.081058+00:00
-- url     : https://prove2.me/theorems/a11ee379-42e0-530d-877c-2d5fd2305b78
-- title:
--   Iw KC: gram unitary mul
-- statement:
--   The Iw KC construction uses the gram unitary mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L166-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L166-L169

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

theorem GlobalTheory.Dec.IwKC.gram_unitary_mul {k b : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (k * b)ᴴ * (k * b) = bᴴ * b := by sorry
