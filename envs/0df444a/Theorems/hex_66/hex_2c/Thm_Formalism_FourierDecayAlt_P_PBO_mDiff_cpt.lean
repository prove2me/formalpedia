-- Prove2me | Theorems.hex_66.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBO_mDiff_cpt
-- name    : Formalism.FourierDecayAlt.P.PBO.mDiff_cpt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:14.584629+00:00
-- url     : https://prove2.me/theorems/662c4d15-e78a-59b7-9db9-c981749c3126
-- title:
--   PBO: m Diff cpt
-- statement:
--   The PBO construction uses the m Diff cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormWaveMDiff.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormWaveMDiff.lean#L149-L158

import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_b3.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormWaveMDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
open scoped ComplexConjugate
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBO.mDiff_cpt (hP : P5.ThmPActualCpt) (P : M.Par) (p : KB.Pl P Wp Wq) (j : ℕ) (hj : j ≤ P.r)
    (w : List C.Letter) (hw : KB.CutWord P p.l0 w) (σ : ℂ)
    (x : Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) (hx : ∀ e, KB.CptCoef (p.T.bs j) (x e)) :
    ∀ e, KB.CptCoef (p.T.bs j) (mDiff (p.T.bs j) σ w x e) := by sorry
