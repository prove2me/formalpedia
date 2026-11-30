-- Prove2me | Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
-- name    : Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra.pd_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T15:11:30.193028+00:00
-- url     : https://prove2.me/theorems/8333db87-efa3-4cef-a081-c9f835ce5246
-- title:
--   Partial Derivative Algebra: pd mul
-- statement:
--   The Partial Derivative Algebra construction uses the pd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HomogeneityNaturalDegree.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HomogeneityNaturalDegree.lean#L39-L45

import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MvPolynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
variable {N : ℕ}

theorem Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra.pd_mul {a b : ℕ} {P Q : Matrix (Fin N) (Fin N) ℂ → ℂ} (hP : U.IsPolyDeg a P) (hQ : U.IsPolyDeg b Q) :
    U.IsPolyDeg (a + b) (fun g => P g * Q g) := by sorry
