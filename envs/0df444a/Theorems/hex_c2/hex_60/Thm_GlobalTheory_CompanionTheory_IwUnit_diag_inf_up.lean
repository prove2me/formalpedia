-- Prove2me | Theorems.hex_c2.hex_60.Thm_GlobalTheory_CompanionTheory_IwUnit_diag_inf_up
-- name    : GlobalTheory.CompanionTheory.IwUnit.diag_inf_up
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:20.041134+00:00
-- url     : https://prove2.me/theorems/c2600c61-950a-5767-83d4-9f779b102c26
-- title:
--   Iw Unit: diag inf up
-- statement:
--   The Iw Unit construction uses the diag inf up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L214-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L214-L216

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

theorem GlobalTheory.CompanionTheory.IwUnit.diag_inf_up : (diagSub : Subgroup (GL (Fin n) L)) ⊓ upSub = ⊥ := by sorry
