-- Prove2me | Theorems.hex_c0.hex_54.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_good_of_type
-- name    : Formalism.FourierDecayAlt.P.Topx1.vecw_good_of_type
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:51:48.767326+00:00
-- url     : https://prove2.me/theorems/c054a3ff-a7f4-5bee-b467-6d7891c44736
-- title:
--   Topx1: vecw good of type
-- statement:
--   The Topx1 construction uses the vecw good of type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L1075-L1089
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L1075-L1089

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem Formalism.FourierDecayAlt.P.Topx1.vecw_good_of_type {P : M.Par} {π : B.Mat P.k P.r → (Wp →L[ℂ] Wp)} {z e : Fin (2 * P.r + P.k + 1) → ℂ}
    (TP : Formalism.FourierDecayAlt.Top.TypeProj P π z e) {Bs₀ : Fin (P.k - 1) → Fin (2 * P.r + P.k + 1) → ℂ}
    (hB₀ : Q.IsFrameOf P.k P.r [z, e] Bs₀) (ρ0 : M.Ty P) (x : Wp)
    (hx : ∀ w : ℂ, Q.capRep P.k P.r π Bs₀ w x = M.xC P ρ0 (w - ((P.k : ℂ) - 2) / 2) • x) :
    ∑ ρ, TP.E ρ x = x := by sorry
