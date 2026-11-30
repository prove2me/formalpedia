-- Prove2me | Theorems.hex_76.hex_c5.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_diag
-- name    : GlobalTheory.CompanionTheory.IwUnit.theta_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:25:31.034051+00:00
-- url     : https://prove2.me/theorems/76c561f6-cd7d-5a12-a58b-f1301e9b89aa
-- title:
--   Iw Unit: theta diag
-- statement:
--   The Iw Unit construction uses the theta diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L179-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L179-L185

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

theorem GlobalTheory.CompanionTheory.IwUnit.theta_diag (σ : L →+* L) {g : GL (Fin n) L} (hg : g ∈ (diagSub : Subgroup (GL (Fin n) L))) :
    theta σ g ∈ (diagSub : Subgroup (GL (Fin n) L)) := by sorry
