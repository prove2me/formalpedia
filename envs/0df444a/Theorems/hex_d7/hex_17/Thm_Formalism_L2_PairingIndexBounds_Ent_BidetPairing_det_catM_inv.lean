-- Prove2me | Theorems.hex_d7.hex_17.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_det_catM_inv
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.det_catM_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:35.600165+00:00
-- url     : https://prove2.me/theorems/d717dead-856d-5c07-ad37-95ebec1c9afc
-- title:
--   Bidet Pairing: det cat M inv
-- statement:
--   The Bidet Pairing construction uses the det cat M inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L278-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L278-L313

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

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.det_catM_inv {A : Type*} [CommRing A] {n : ℕ} (h : ℕ) (hh : h ≤ n) (x : Fin n → ℕ → A)
    (Xm Z : Matrix (Fin n) (Fin n) A) (hXm : ∀ a t, Xm a t = x a (n - 1 - t.val)) (hZX : Z * Xm = 1)
    (hXZ : Xm * Z = 1) (Y : Matrix (Fin n) (Fin n) A) :
    (catM h Y x).det = (catM h Xm x).det *
      (Matrix.of fun p q : Fin (n - h) =>
        (Z * Y) (Fin.castLE (Nat.sub_le n h) p) (Fin.castLE (Nat.sub_le n h) q)).det := by sorry
