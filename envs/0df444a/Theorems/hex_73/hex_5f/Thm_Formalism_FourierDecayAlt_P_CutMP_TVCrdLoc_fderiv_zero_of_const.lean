-- Prove2me | Theorems.hex_73.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdLoc_fderiv_zero_of_const
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc.fderiv_zero_of_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:56:19.493036+00:00
-- url     : https://prove2.me/theorems/735f20f7-e2e8-5987-ab2e-bc8cc2d34bde
-- title:
--   TVCrd Loc: fderiv zero of const
-- statement:
--   The TVCrd Loc construction uses the fderiv zero of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrdLoc.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrdLoc.lean#L43-L53

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_2e.hex_81.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRPres
import Definitions.hex_6d.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex
import Definitions.hex_ca.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc.fderiv_zero_of_const {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : (Fin r → ℂ) → F}
    {x v : Fin r → ℂ} (hd : DifferentiableAt ℝ h x) (hc : ∀ t : ℝ, h (x + t • v) = h x) :
    fderiv ℝ h x v = 0 := by sorry
