-- Prove2me | Theorems.hex_b9.hex_88.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_quantum_minor_point_evaluation
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.quantum_minor_point_evaluation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:38.97969+00:00
-- url     : https://prove2.me/theorems/b988257a-7706-56c8-a8ed-6d8132404a63
-- title:
--   Capelli Expansion Lemmas: quantum minor point evaluation
-- statement:
--   The Capelli Expansion Lemmas construction uses the quantum minor point evaluation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepALevel.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepALevel.lean#L53-L57

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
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
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
variable (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → E}
  (hJ : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J) (hr : RightEq k r z' l.castSucc D J)
include hz hz' hl hr

theorem Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.quantum_minor_point_evaluation {m : ℕ} (f b : Fin m → Fin (mdim k r l.succ)) (u : ℂ) {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r}
    (hg : g ∈ Glev k r l.succ) (hgD : g ∈ Dc1 l D c) :
    qminorOp (EH k r) (posL k r l.castSucc ∘ bE (e0 k l) (v0 k l ∘ f)) (posL k r l.castSucc ∘ bE (e0 k l) (v0 k l ∘ b))
        u J (w1 k r l (c l) * g) =
      evP (ho1 l hD.1) (rho E R.w l hD.1 (J0 hD.1 hJ)) c g (borderedMinorImage E l hD.1 z z' f b u) := by sorry
