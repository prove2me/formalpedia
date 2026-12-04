-- Prove2me | Theorems.hex_97.hex_ba.Thm_Formalism_FourierDecayAlt_P_PBG_pairJ_sesq_right
-- name    : Formalism.FourierDecayAlt.P.PBG.pairJ_sesq_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:54:59.602158+00:00
-- url     : https://prove2.me/theorems/97baa41f-6611-5bbe-85e8-656240fb5dda
-- title:
--   PBG: pair J sesq right
-- statement:
--   The PBG construction uses the pair J sesq right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean#L128-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean#L128-L143

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  (P0 : M.Par) (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1)) (w : List C.Letter)

theorem Formalism.FourierDecayAlt.P.PBG.pairJ_sesq_right : ∀ (ys : List ℝ) (x : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp))
    (y₁ y₂ : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)) (c : ℂ),
    DecV x → DecV y₁ → DecV y₂ →
    KB.pairJ (D.formLev T s j w) ys x (y₁ + c • y₂) =
      KB.pairJ (D.formLev T s j w) ys x y₁ + conj c * KB.pairJ (D.formLev T s j w) ys x y₂
  := by sorry
