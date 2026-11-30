-- Prove2me | Theorems.hex_55.hex_86.Thm_GlobalTheory_T_siegel_imag_inverse_identity
-- name    : GlobalTheory.T.siegel_imag_inverse_identity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:46:31.833933+00:00
-- url     : https://prove2.me/theorems/558642dd-340a-512f-b159-c7915efca30b
-- title:
--   T: siegel imag inverse identity
-- statement:
--   The T construction uses the siegel imag inverse identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelImagInverseIdentityStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelImagInverseIdentityStatement.lean#L8-L10

import Mathlib
import Definitions.hex_1e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelImagInverseIdentity
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelImagInverseIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_imag_inverse_identity : ∀ {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (hT : GlobalTheory.IsSiegel T),
    ((T.map fun t => (t.im : ℂ))⁻¹)ᵀ * ((2 : ℂ) • T.map fun t => (t.im : ℂ)) = 2 := by sorry
