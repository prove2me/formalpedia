-- Prove2me | Theorems.hex_7a.hex_e8.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_ptEntry_append
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.ptEntry_append
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:14:08.614666+00:00
-- url     : https://prove2.me/theorems/7ae87708-93c5-4666-a6b4-3ff2209ce9da
-- title:
--   Vandermonde Polynomial Integral: pt Entry append
-- statement:
--   The Vandermonde Polynomial Integral construction uses the pt Entry append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerMatrixRightTranslate.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerMatrixRightTranslate.lean#L19-L35

import Definitions.hex_4f.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixFirstLineZero
import Definitions.hex_5e.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixRightTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBG

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.ptEntry_append (h : C.LPt) (s : ℕ) (t : ℂ) (a b : ℕ) :
    D.ptEntry (h ++ [(s, t)]) a b =
      if a < D.ptSize h ∧ b < D.ptSize h then D.ptEntry h a b
      else if D.ptSize h ≤ a ∧ D.ptSize h ≤ b then
        (if a - D.ptSize h < s ∧ b - D.ptSize h < s ∧ (a - D.ptSize h) + (b - D.ptSize h) + 1 = s then t else 0)
      else 0 := by sorry
