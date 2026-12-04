-- Prove2me | Theorems.hex_d2.hex_8e.Thm_Formalism_FourierDecayAlt_P_CutSH_opc_fderiv
-- name    : Formalism.FourierDecayAlt.P.CutSH.opc_fderiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:32.46137+00:00
-- url     : https://prove2.me/theorems/d28ea6ff-4902-5cfb-80c3-417dad34c11c
-- title:
--   Cut SH: opc fderiv
-- statement:
--   The Cut SH construction uses the opc fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHOpClosed.lean#L76-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHOpClosed.lean#L76-L124

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_d3.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamAlg
import Definitions.hex_2c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamDeriv
import Definitions.hex_9b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHRepLin
import Definitions.hex_4f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHCellTie
import Definitions.hex_ff.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFDeriv
import Definitions.hex_e5.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHOpClosed
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}

theorem Formalism.FourierDecayAlt.P.CutSH.opc_fderiv (h5 : FamJFDeriv) (h6 : CellTie) (T : D.LevTower P.k P.r Wp Wq)
    (hP : IsPlace P T.base.z T.base.z' T.base.π T.base.π') (hT : D.TowerNormalised T) (j : ℕ) (hj : j + 1 ≤ P.r)
    (hPj : IsPlace (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')
    (hPs : IsPlace (JC.parLev P (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z' (T.bs (j + 1)).π (T.bs (j + 1)).π')
    (Ψ : RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')
    (G : ℂ → B.Mat P.k (P.r - (j + 1)) → (Wq →L[ℂ] Wp)) (hG : GoodFam T j G) (hR : Rep T j hj Ψ G)
    (t : ℂ) (ht : t ≠ 0) (x : (Fin (P.r - (j + 1)) → ℂ) × Mx P.k (P.r - (j + 1)))
    (hx : x ∈ DomR P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z') (v : ℂ) :
    fderiv ℝ (fun c' => (Ψ : Fn P.k (P.r - j) (Wq →L[ℂ] Wp)) c' (gi j hj x.2)) (cc j hj t x.1)
        (Pi.single (⟨0, by omega⟩ : Fin (P.r - j)) v) =
      resG P.k (P.r - (j + 1)) (Fin.last _) (B.JF (T.bs (j + 1)) (famP j G v t)) x.1 x.2 := by sorry
