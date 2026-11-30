-- Prove2me | Theorems.hex_95.hex_53.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_levTower_bs_z__eq_castV_liftVec_9e54552ddca7
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_levTower_bs_z__eq_castV_liftVec_9e54552ddca7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:22.826147+00:00
-- url     : https://prove2.me/theorems/95532766-ad30-5460-ac37-b02fe7883115
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH lev Tower bs z  eq cast V lift Vec 9e54552ddca7: P2 M Formalism Fourier Decay Alt P PBH lev Tower bs z  eq cast V lift Vec 9e54552ddca7
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH lev Tower bs z  eq cast V lift Vec 9e54552ddca7 construction uses the P2 M Formalism Fourier Decay Alt P PBH lev Tower bs z  eq cast V lift Vec 9e54552ddca7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Tower.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Tower.lean#L51-L61

import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ}
variable {r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_PBH_levTower_bs_z__eq_castV_liftVec_9e54552ddca7 (T : D.LevTower k r Wp Wq) (j : ℕ) (hj : j + 1 ≤ r) :
    (T.bs j).z' = D.castV (by omega : 1 + (r - (j + 1)) = r - j) (liftVec k 1 (r - (j + 1)) (T.bs (j + 1)).z') := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«levTower_bs_z'_eq_castV_liftVec» := P2M_Formalism_FourierDecayAlt_P_PBH_levTower_bs_z__eq_castV_liftVec_9e54552ddca7
