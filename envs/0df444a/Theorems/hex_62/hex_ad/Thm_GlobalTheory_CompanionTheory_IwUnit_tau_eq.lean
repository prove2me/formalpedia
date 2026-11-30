-- Prove2me | Theorems.hex_62.hex_ad.Thm_GlobalTheory_CompanionTheory_IwUnit_tau_eq
-- name    : GlobalTheory.CompanionTheory.IwUnit.tau_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:23.693311+00:00
-- url     : https://prove2.me/theorems/62ad7ce6-1397-5467-a2ad-3fe27b1ec714
-- title:
--   Iw Unit: tau eq
-- statement:
--   The Iw Unit construction uses the tau eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L93-L97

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

theorem GlobalTheory.CompanionTheory.IwUnit.tau_eq (σ : L →+* L) (M : Matrix (Fin n) (Fin n) L) :
    tau σ M = antiJ L n * cT σ M * antiJ L n := by sorry
