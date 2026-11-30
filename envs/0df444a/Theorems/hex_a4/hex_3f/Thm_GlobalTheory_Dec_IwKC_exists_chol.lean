-- Prove2me | Theorems.hex_a4.hex_3f.Thm_GlobalTheory_Dec_IwKC_exists_chol
-- name    : GlobalTheory.Dec.IwKC.exists_chol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:23.797721+00:00
-- url     : https://prove2.me/theorems/a43fd25e-1872-5f09-a68f-b16c5db6abbd
-- title:
--   Iw KC: exists chol
-- statement:
--   The Iw KC construction uses the exists chol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L129-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L129-L164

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

theorem GlobalTheory.Dec.IwKC.exists_chol {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) :
    ∃ b : Matrix (Fin n) (Fin n) ℂ, IsLo b ∧ (∀ i, 0 < b i i) ∧ bᴴ * b = gᴴ * g := by sorry
