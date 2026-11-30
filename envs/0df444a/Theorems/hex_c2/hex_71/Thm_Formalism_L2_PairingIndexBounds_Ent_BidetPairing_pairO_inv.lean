-- Prove2me | Theorems.hex_c2.hex_71.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_pairO_inv
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.pairO_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:28.525268+00:00
-- url     : https://prove2.me/theorems/c271a835-681e-51ae-ad7a-fc5cc9911487
-- title:
--   Bidet Pairing: pair O inv
-- statement:
--   The Bidet Pairing construction uses the pair O inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L374-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L374-L397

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

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.pairO_inv (L : Type) [Field L] [CharZero L] (n : ℕ) (μ : Fin n → ℕ) (hμ : Antitone μ) (c : ℕ)
    (hc : ∀ t, μ t ≤ c) (x : Fin n → ℕ → L) (Z : Matrix (Fin n) (Fin n) L)
    (hZX : Z * Matrix.of (fun a t : Fin n => x a (n - 1 - t.val)) = 1)
    (hXZ : Matrix.of (fun a t : Fin n => x a (n - 1 - t.val)) * Z = 1)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) : lhsO L n μ c x I = rhsO L n μ c x I := by sorry
