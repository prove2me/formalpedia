-- Prove2me | Theorems.hex_bd.hex_7c.Thm_Formalism_FourierDecayAlt_P_PBF_actOp_nice_bsr
-- name    : Formalism.FourierDecayAlt.P.PBF.actOp_nice_bsr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:17:58.641384+00:00
-- url     : https://prove2.me/theorems/bd7cdda8-a19e-5fdb-aa96-09b498f85a7c
-- title:
--   PBF: act Op nice bsr
-- statement:
--   The PBF construction uses the act Op nice bsr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MemLevelZeroOfMemGroup.lean#L126-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MemLevelZeroOfMemGroup.lean#L126-L159

import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
open scoped ComplexConjugate ComplexOrder
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBF.actOp_nice_bsr (P0 : M.Par) (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1))
    (w : List C.Letter) (F : Ix (Fin w.length) → Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)) {ε R : ℝ}
    (hF : ∀ a, JC.NiceCoef (T.bs j) ε (F a)) (hR : ∀ a, BSR R (F a)) (a : Ix (Fin w.length)) :
    JC.NiceCoef (T.bs j) ε (D.actOp (D.RRlev T s j w) F a) ∧ BSR R (D.actOp (D.RRlev T s j w) F a) := by sorry
