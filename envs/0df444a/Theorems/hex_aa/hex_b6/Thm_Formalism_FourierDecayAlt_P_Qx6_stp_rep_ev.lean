-- Prove2me | Theorems.hex_aa.hex_b6.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_rep_ev
-- name    : Formalism.FourierDecayAlt.P.Qx6.stp_rep_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:38:38.883429+00:00
-- url     : https://prove2.me/theorems/aab67751-1e42-5b99-b9fa-c2a0e0bcc17b
-- title:
--   Qx6: stp rep ev
-- statement:
--   The Qx6 construction uses the stp rep ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2282-L2287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2282-L2287

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.Qx6.stp_rep_ev {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)} (ho : IsOpen (UU Dc))
    {T : Fn k r E → Fn k r E} {b : Module.End ℂ (sfData E L ho).V} (h : HatData.Rep (sfData E L ho) T b)
    {Φ : Fn k r E} (hΦ : SmoothFam k r L (UU Dc) Φ) {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r}
    (hg : g ∈ Glev k r L) (hgD : g ∈ Dc c) : T Φ c g = evP ho ((sfData E L ho).toV Φ hΦ) c g b := by sorry
