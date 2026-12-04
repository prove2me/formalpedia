-- Prove2me | Theorems.hex_9e.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_NL_re
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.NL_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:30.205903+00:00
-- url     : https://prove2.me/theorems/9e3b0006-9980-5cc3-8d44-56e2d4d5acb6
-- title:
--   Capelli Expansion Lemmas: NL re
-- statement:
--   The Capelli Expansion Lemmas construction uses the NL re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L97-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L97-L118

import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_88.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepA
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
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
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.NL_re (z z' : Fin (2 * (r + 1) + k + 1) → ℂ) (u : ℂ) (f : Mx k (r + 1) → E) (x : Mx k (r + 1)) :
    NL k (r + 1) z z' (Fin.last r).castSucc u f x =
      ∑ s : Fin (mdim k (r + 1) (Fin.last r).succ), ∑ t : Fin (mdim k (r + 1) (Fin.last r).succ),
        ((((-1 : ℤ) ^ ((s : ℕ) + (t : ℕ)) : ℤ) : ℂ) * xbv k (r + 1) z' (Fin.last r).succ s *
          (x⁻¹ *ᵥ z) (posL k (r + 1) (Fin.last r).succ t)) •
          qminorOp (EH k (r + 1)) (posL k (r + 1) (Fin.last r).castSucc ∘ bE (e0 k (Fin.last r)) (v0 k (Fin.last r) ∘ skip1 s))
            (posL k (r + 1) (Fin.last r).castSucc ∘ bE (e0 k (Fin.last r)) (v0 k (Fin.last r) ∘ skip1 t)) u f x := by sorry
