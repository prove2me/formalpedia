-- Prove2me | Theorems.hex_5d.hex_96.Thm_GlobalTheory_CompanionTheory_IwUnit_up_inf_bt
-- name    : GlobalTheory.CompanionTheory.IwUnit.up_inf_bt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:18.730915+00:00
-- url     : https://prove2.me/theorems/5d963339-7e2e-5436-a88e-06b55e5961b0
-- title:
--   Iw Unit: up inf bt
-- statement:
--   The Iw Unit construction uses the up inf bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L205-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L205-L212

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

theorem GlobalTheory.CompanionTheory.IwUnit.up_inf_bt : (upSub : Subgroup (GL (Fin n) L)) ⊓ btSub (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) = ⊥ := by sorry
