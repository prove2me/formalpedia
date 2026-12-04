-- Prove2me | Theorems.hex_4d.hex_19.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_EigenvectorOrthogonality_mulVec_inv_cancel
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.EigenvectorOrthogonality.mulVec_inv_cancel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:32:33.341291+00:00
-- url     : https://prove2.me/theorems/4d193a82-6cce-5f0d-af15-061094e55394
-- title:
--   Eigenvector Orthogonality: mul Vec inv cancel
-- statement:
--   The Eigenvector Orthogonality construction uses the mul Vec inv cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoEigOrth.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoEigOrth.lean#L57-L59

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
open Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.EigenvectorOrthogonality
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.EigenvectorOrthogonality.mulVec_inv_cancel {h : Mx k r} {z : Fin (2 * r + k + 1) → ℂ} (hh : h ∈ UWset k r z) (v : Fin (2 * r + k + 1) → ℂ) :
    h *ᵥ (h⁻¹ *ᵥ v) = v := by sorry
