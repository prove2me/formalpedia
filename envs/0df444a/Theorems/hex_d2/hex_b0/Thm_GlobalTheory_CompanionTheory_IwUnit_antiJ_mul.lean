-- Prove2me | Theorems.hex_d2.hex_b0.Thm_GlobalTheory_CompanionTheory_IwUnit_antiJ_mul
-- name    : GlobalTheory.CompanionTheory.IwUnit.antiJ_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:25:56.967229+00:00
-- url     : https://prove2.me/theorems/d2b0307d-5d7f-5248-9b85-273d155583f0
-- title:
--   Iw Unit: anti J mul
-- statement:
--   The Iw Unit construction uses the anti J mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L69-L75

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

theorem GlobalTheory.CompanionTheory.IwUnit.antiJ_mul (M : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    (antiJ L n * M) i j = M (Fin.rev i) j := by sorry
