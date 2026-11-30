-- Prove2me | Theorems.hex_94.hex_e7.Thm_Formalism_FourierDecayAlt_P_A6x4_mulR_mul_unit
-- name    : Formalism.FourierDecayAlt.P.A6x4.mulR_mul_unit
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:50:48.798019+00:00
-- url     : https://prove2.me/theorems/94e74dc5-4498-4383-b270-a6655f62a6b8
-- title:
--   A6x4: mul R mul unit
-- statement:
--   The A6x4 construction uses the mul R mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModulusLocallyConstant.lean#L354-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModulusLocallyConstant.lean#L354-L363

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_6b.hex_71.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModulusLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.A6x4
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] {R : Subring K}
  {ψ : AddChar K ℂ}

theorem Formalism.FourierDecayAlt.P.A6x4.mulR_mul_unit {z v w : K} (hvw : v * w = 1) (hv : v ∈ R) (hw : w ∈ R) :
    mulR R (z * v) = mulR R z := by sorry
