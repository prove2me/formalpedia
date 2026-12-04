-- Prove2me | Theorems.hex_9c.hex_8f.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_norm_letter_scal
-- name    : Formalism.FourierDecayAlt.P.StandardPairingDecay.norm_letter_scal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:32:09.853465+00:00
-- url     : https://prove2.me/theorems/9c8f7d35-ba75-5ff2-b0df-af7379ca480d
-- title:
--   Standard Pairing Decay: norm letter scal
-- statement:
--   The Standard Pairing Decay construction uses the norm letter scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormLetterScal.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormLetterScal.lean#L12-L13

import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_ab.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormLetterScal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardPairingDecay
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
open scoped ComplexConjugate

theorem Formalism.FourierDecayAlt.P.StandardPairingDecay.norm_letter_scal (σ : ℂ) (b : Bool) : ‖(if b then σ else conj σ)‖ = ‖σ‖ := by sorry
