-- Prove2me | Theorems.hex_ba.hex_f0.Thm_GlobalTheory_CompanionTheory_IwUnit_mem_GU_iff
-- name    : GlobalTheory.CompanionTheory.IwUnit.mem_GU_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:24:39.395097+00:00
-- url     : https://prove2.me/theorems/baf0490f-07ad-5830-8dd8-bbc07e271cf8
-- title:
--   Iw Unit: mem GU iff
-- statement:
--   The Iw Unit construction uses the mem GU iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L125-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L125-L155

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwUnit.mem_GU_iff [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {g : GL (Fin n) L} :
    g ∈ GU σ n ↔ theta σ g = g := by sorry
