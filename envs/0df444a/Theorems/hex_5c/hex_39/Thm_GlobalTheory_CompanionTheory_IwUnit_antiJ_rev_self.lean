-- Prove2me | Theorems.hex_5c.hex_39.Thm_GlobalTheory_CompanionTheory_IwUnit_antiJ_rev_self
-- name    : GlobalTheory.CompanionTheory.IwUnit.antiJ_rev_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:25:29.894619+00:00
-- url     : https://prove2.me/theorems/5c39f1c9-37c9-567f-8bf0-4265edc70b61
-- title:
--   Iw Unit: anti J rev self
-- statement:
--   The Iw Unit construction uses the anti J rev self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L60-L61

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

theorem GlobalTheory.CompanionTheory.IwUnit.antiJ_rev_self (i : Fin n) : antiJ L n (Fin.rev i) i = 1 := by sorry
