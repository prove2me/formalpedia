-- Prove2me | Theorems.hex_bb.hex_ad.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_good_of_eig
-- name    : Formalism.FourierDecayAlt.P.Topx1.vecw_good_of_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:39:26.599593+00:00
-- url     : https://prove2.me/theorems/bbadf260-ba7e-54c7-8963-434a6d8f5b34
-- title:
--   Topx1: vecw good of eig
-- statement:
--   The Topx1 construction uses the vecw good of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L1091-L1142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L1091-L1142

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

theorem Formalism.FourierDecayAlt.P.Topx1.vecw_good_of_eig {P : M.Par} (hOK : P.OK) {π : B.Mat P.k P.r → (Wp →L[ℂ] Wp)}
    {z e : Fin (2 * P.r + P.k + 1) → ℂ} (hz : inWb P.k P.r z) (hT : 0 < Tz P.k P.r z)
    (hty : Q.IsType P.k P.r z π P.u) (he : inWb P.k P.r e) (hez : herm (Hpk P.k P.r) e z = 0)
    (hee : herm (Hpk P.k P.r) e e = 1) (TP : Formalism.FourierDecayAlt.Top.TypeProj P π z e)
    {Bs₀ : Fin (P.k - 1) → Fin (2 * P.r + P.k + 1) → ℂ} (hB₀ : Q.IsFrameOf P.k P.r [z, e] Bs₀)
    (σ : M.Ty (parametersUPrimeForU P)) (x : Wp)
    (hx : ∀ w : ℂ, Q.capRep P.k P.r π Bs₀ w x = M.xC (parametersUPrimeForU P) σ (w - ((P.k : ℂ) - 2) / 2) • x) :
    ∑ ρ, TP.E ρ x = x := by sorry
