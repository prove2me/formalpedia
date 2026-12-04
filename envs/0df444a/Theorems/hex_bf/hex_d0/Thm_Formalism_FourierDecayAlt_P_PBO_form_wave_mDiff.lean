-- Prove2me | Theorems.hex_bf.hex_d0.Thm_Formalism_FourierDecayAlt_P_PBO_form_wave_mDiff
-- name    : Formalism.FourierDecayAlt.P.PBO.form_wave_mDiff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:53:30.004204+00:00
-- url     : https://prove2.me/theorems/bfd0c211-4ba2-55b8-8165-f10495897a24
-- title:
--   PBO: form wave m Diff
-- statement:
--   The PBO construction uses the form wave m Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormWaveMDiff.lean#L160-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormWaveMDiff.lean#L160-L201

import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_b3.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormWaveMDiff
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form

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

theorem Formalism.FourierDecayAlt.P.PBO.form_wave_mDiff (P : M.Par) (p : KB.Pl P Wp Wq) (j : ℕ) (hj : j ≤ P.r) (w : List C.Letter)
    (x y : Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp))
    (hx : ∀ e, KB.CptCoef (p.T.bs j) (x e)) (hy : ∀ e, KB.CptCoef (p.T.bs j) (y e)) (s σ : ℂ) :
    p.form j hj w (KB.waveG (p.T.bs j) s w (mDiff (p.T.bs j) σ w x)) y =
      p.form j hj w (KB.waveG (p.T.bs j) (s + 3 * σ) w x) y - 3 * p.form j hj w (KB.waveG (p.T.bs j) (s + 2 * σ) w x) y +
        3 * p.form j hj w (KB.waveG (p.T.bs j) (s + σ) w x) y - p.form j hj w (KB.waveG (p.T.bs j) s w x) y := by sorry
