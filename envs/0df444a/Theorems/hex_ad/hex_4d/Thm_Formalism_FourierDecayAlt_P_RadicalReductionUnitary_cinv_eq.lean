-- Prove2me | Theorems.hex_ad.hex_4d.Thm_Formalism_FourierDecayAlt_P_RadicalReductionUnitary_cinv_eq
-- name    : Formalism.FourierDecayAlt.P.RadicalReductionUnitary.cinv_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:56:06.287618+00:00
-- url     : https://prove2.me/theorems/ad4d5cde-d0fe-4a2a-800c-63c6f72819ce
-- title:
--   Radical Reduction Unitary: cinv eq
-- statement:
--   The Radical Reduction Unitary construction uses the cinv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionUnitary.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionUnitary.lean#L44-L45

import Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
import Definitions.hex_e4.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RadicalReductionUnitary
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD Formalism.FourierDecayAlt.P.NFRadRedL
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.RadicalReductionUnitary.cinv_eq (g : Q.Mx k r) : cinv g = Ring.inverse (g + 1) * (g - 1) := by sorry
