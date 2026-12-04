-- Prove2me | Theorems.hex_d1.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_eigenvector_orthogonality_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.eigenvector_orthogonality_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:32:50.739895+00:00
-- url     : https://prove2.me/theorems/d15ed9ca-104b-554d-bd4f-fd7a5839e844
-- title:
--   PRho Cut: eigenvector orthogonality holds
-- statement:
--   The PRho Cut construction uses the eigenvector orthogonality holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoEigOrth.lean#L69-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoEigOrth.lean#L69-L137

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_c3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open EigenvectorOrthogonality

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.eigenvector_orthogonality_holds : EigOrth := by sorry
