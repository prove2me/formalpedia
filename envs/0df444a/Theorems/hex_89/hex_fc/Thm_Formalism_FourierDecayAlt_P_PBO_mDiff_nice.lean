-- Prove2me | Theorems.hex_89.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBO_mDiff_nice
-- name    : Formalism.FourierDecayAlt.P.PBO.mDiff_nice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:14.052486+00:00
-- url     : https://prove2.me/theorems/89fcda57-14f6-5a91-9a41-2c33ddb76e15
-- title:
--   PBO: m Diff nice
-- statement:
--   The PBO construction uses the m Diff nice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormWaveMDiff.lean#L132-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormWaveMDiff.lean#L132-L140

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
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBO.mDiff_nice (Bs : B.RealPlaceData k ρ Wp Wq) (σ : ℂ) (w : List C.Letter) (ε : ℝ)
    (x : Wd.Ix (Fin w.length) → B.Mat k ρ → (Wq →L[ℂ] Wp)) (hx : ∀ e, JC.NiceCoef Bs ε (x e)) :
    ∀ e, JC.NiceCoef Bs ε (mDiff Bs σ w x e) := by sorry
