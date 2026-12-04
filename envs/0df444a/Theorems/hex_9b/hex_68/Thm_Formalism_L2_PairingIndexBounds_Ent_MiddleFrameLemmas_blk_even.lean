-- Prove2me | Theorems.hex_9b.hex_68.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_blk_even
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.blk_even
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:31.904638+00:00
-- url     : https://prove2.me/theorems/9b685cdf-37b4-592b-a55c-c245209913c1
-- title:
--   Middle Frame Lemmas: blk even
-- statement:
--   The Middle Frame Lemmas construction uses the blk even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L184-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L184-L206

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_le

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
include hπ hn hμ hc hht

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.blk_even (hs : sz = fun k => colH μ k.val) (I : ∀ k, Fin (sz k) → Fin n) (hI : ∀ k, Function.Injective (I k)) :
    ∃ J : Fin c → ℕ → Fin n, ∀ (h : Matrix (Fin n) (Fin n) K) (z w : Fin n → ℕ → K),
      (mulC h.transpose z = fun a i => (if a.val < i0 then π⁻¹ else 1) * w a i) →
      fockR (hvE (fun a i => C (z a i)) (yV K n) c (fun k => colH μ k.val) (fun k => colH_le μ k.val))
          (rowAct K h.transpose (bideterminant K sz hsz I)) =
        π ^ (-((∑ k : Fin c, min (ht k.val) i0 : ℕ) : ℤ)) * cN K μ *
          ∏ k : Fin c, (π ^ (min (ht k.val) i0 - ((Finset.range (ht k.val)).filter fun i' => (J k i').val < i0).card) *
            (Matrix.of fun i i' : Fin (ht k.val) => w (J k i'.val) i.val).det) := by sorry
