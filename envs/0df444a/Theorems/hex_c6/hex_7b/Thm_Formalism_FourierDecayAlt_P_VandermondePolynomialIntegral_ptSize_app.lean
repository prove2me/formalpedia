-- Prove2me | Theorems.hex_c6.hex_7b.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_ptSize_app
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.ptSize_app
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:28:24.215131+00:00
-- url     : https://prove2.me/theorems/c67beb9b-adeb-5b60-9766-6cab144033e4
-- title:
--   Vandermonde Polynomial Integral: pt Size app
-- statement:
--   The Vandermonde Polynomial Integral construction uses the pt Size app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothOnHOfLoc.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothOnHOfLoc.lean#L24-L25

import Definitions.hex_ab.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterStabilizerEqOne
import Definitions.hex_03.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothOnHOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.ptSize_app (h : C.LPt) (s : ℕ) (t : ℂ) : D.ptSize (h ++ [(s, t)]) = D.ptSize h + s := by sorry
