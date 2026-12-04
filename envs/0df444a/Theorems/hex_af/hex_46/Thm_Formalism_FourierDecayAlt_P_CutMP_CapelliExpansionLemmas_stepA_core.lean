-- Prove2me | Theorems.hex_af.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_stepA_core
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.stepA_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:31.256773+00:00
-- url     : https://prove2.me/theorems/af4627a6-16be-58fb-aa15-4271f4b08731
-- title:
--   Capelli Expansion Lemmas: step A core
-- statement:
--   The Capelli Expansion Lemmas construction uses the step A core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L129-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L129-L254

import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_88.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepA
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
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
open Matrix Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.stepA_core (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq]
    [NormedSpace ℂ Wq] (z z' : Fin (2 * (r + 1) + k + 1) → ℂ) (π : Mx k (r + 1) → (Wp →L[ℂ] Wp))
    (π' : Mx k (r + 1) → (Wq →L[ℂ] Wq)) (D : Set (Mx k (r + 1))) (Y : ℂ) (hz : inWb k (r + 1) z)
    (hz' : inWb k (r + 1) z') (hD : IsDom k (r + 1) z z' 0 D) (J : Mx k (r + 1) → (Wq →L[ℂ] Wp))
    (hJ : J ∈ FFl k (r + 1) z z' π π' 0 D) (c : Fin (r + 1) → ℂ) (hc : c ∈ OmX (r + 1)) (g : Mx k (r + 1))
    (hg : g ∈ Glev k (r + 1) (Fin.last r).succ) (hcg : wCell k (r + 1) (Fin.last r).succ c * g ∈ D) :
    FN k (r + 1) z z' Y J (Fin.last r).castSucc c g =
      (Y • FN k (r + 1) z z' Y J (Fin.last r).succ + Q.crd (pOp (Fin.last r)) (FN k (r + 1) z z' Y J (Fin.last r).succ) -
        Q.crd (ciOp (Fin.last r)) (Q.QL k (r + 1) z z' (Fin.last r).succ Y 1 1
          (Q.resG k (r + 1) (Fin.last r).succ J))) c g := by sorry
