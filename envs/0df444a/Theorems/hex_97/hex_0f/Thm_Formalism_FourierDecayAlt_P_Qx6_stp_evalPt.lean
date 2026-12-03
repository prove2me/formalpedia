-- Prove2me | Theorems.hex_97.hex_0f.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_evalPt
-- name    : Formalism.FourierDecayAlt.P.Qx6.stp_evalPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:26:47.565353+00:00
-- url     : https://prove2.me/theorems/970f8167-3c93-5ce4-9a5c-d7eb1aa1f326
-- title:
--   Qx6: stp eval Pt
-- statement:
--   The Qx6 construction uses the stp eval Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2305-L2316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2305-L2316

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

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

theorem Formalism.FourierDecayAlt.P.Qx6.stp_evalPt (hW : WeylLevelElementFacts) (hD : IsOpen D) {J : Mx k r → E} (hJ : SmoothLev k r l.castSucc D J)
    {VL : Submodule ℂ (levData E l.castSucc hD).V} {t : ℕ} {a b : Fin t → Fin (mdim k r l.castSucc)} {u : ℂ}
    {T' : Module.End ℂ (sfData E l.succ (ho1 l hD)).V}
    (h : IntJ (rho E hW l hD) VL (J0 hD hJ) (qminor (E0 E l.castSucc hD) a b u) T')
    {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r l.succ) (hgD : g ∈ Dc1 l D c) :
    qminorOp (EH k r) (posL k r l.castSucc ∘ a) (posL k r l.castSucc ∘ b) u J (w1 k r l (c l) * g) =
      evP (ho1 l hD) (rho E hW l hD (J0 hD hJ)) c g T' := by sorry
