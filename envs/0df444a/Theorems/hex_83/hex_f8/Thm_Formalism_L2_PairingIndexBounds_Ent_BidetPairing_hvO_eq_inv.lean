-- Prove2me | Theorems.hex_83.hex_f8.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_hvO_eq_inv
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.hvO_eq_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:16.476901+00:00
-- url     : https://prove2.me/theorems/83f8b000-737b-5ae7-b36d-9217a6705223
-- title:
--   Bidet Pairing: hv O eq inv
-- statement:
--   The Bidet Pairing construction uses the hv O eq inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L343-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L343-L369

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.hvO_eq_inv (L : Type) [CommRing L] (n : ℕ) (μ : Fin n → ℕ) (hμ : Antitone μ) (c : ℕ)
    (hc : ∀ t, μ t ≤ c) (x : Fin n → ℕ → L) (Z : Matrix (Fin n) (Fin n) L)
    (hZX : Z * Matrix.of (fun a t : Fin n => x a (n - 1 - t.val)) = 1)
    (hXZ : Matrix.of (fun a t : Fin n => x a (n - 1 - t.val)) * Z = 1) :
    hvO (fun a i => C (x a i)) (yV L n) c (fun k => colH μ k.val) =
      C (∏ k : Fin c, (catM (colH μ k.val) (Matrix.of fun a t : Fin n => x a (n - 1 - t.val)) x).det) *
        rowAct L Z (hw L le_rfl fun t : Fin n => c - μ t.rev) := by sorry
