-- Prove2me | Theorems.hex_4b.hex_29.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_blk_odd
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.blk_odd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:46:54.764174+00:00
-- url     : https://prove2.me/theorems/4b29c70e-2365-45bc-baba-a85eaa2d95c9
-- title:
--   Middle Frame Lemmas: blk odd
-- statement:
--   The Middle Frame Lemmas construction uses the blk odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L209-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L209-L229

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable (K : Type) [Field K] [CharZero K] (π : K) (hπ : π ≠ 0) (n : ℕ) (hn : 0 < n) (μ : Fin n → ℕ) (hμ : Antitone μ) (c : ℕ)
  (hc : ∀ t, μ t ≤ c) (ht : ℕ → ℕ) (hht : ∀ k, colH μ k = ht k) (i0 : ℕ) (sz : Fin c → ℕ) (hsz : ∀ k, sz k ≤ n)
include hn hμ hc hht

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.blk_odd (hs : sz = fun k => n - colH μ k.val) (I : ∀ k, Fin (sz k) → Fin n) (hI : ∀ k, Function.Injective (I k)) :
    ∃ (J : Fin c → ℕ → Fin n) (ε : K), (ε = 1 ∨ ε = -1) ∧ ∀ (h hi : Matrix (Fin n) (Fin n) K), h * hi = 1 →
      ∀ (z w : Fin n → ℕ → K), (mulC hi z = fun a i => (if a.val < i0 then π else 1) * w a i) →
      fockR (hvO (fun a i => C (z a i)) (yV K n) c (fun k => colH μ k.val))
          (rowAct K h.transpose (bideterminant K sz hsz I)) =
        ε * h.det ^ c * cN K (fun t : Fin n => c - μ t.rev) *
          ∏ k : Fin c, (π ^ (((Finset.range (ht k.val)).filter fun i' => (J k i').val < i0).card) *
            (Matrix.of fun i i' : Fin (ht k.val) => w (J k i'.val) i.val).det) := by sorry
