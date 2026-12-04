-- Prove2me | Theorems.hex_ce.hex_0c.Thm_Formalism_FourierDecayAlt_P_PBG_decV_of_nice
-- name    : Formalism.FourierDecayAlt.P.PBG.decV_of_nice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:24:00.667275+00:00
-- url     : https://prove2.me/theorems/ce0c16e4-85d8-5ba3-a3c3-9ee25757d2a1
-- title:
--   PBG: dec V of nice
-- statement:
--   The PBG construction uses the dec V of nice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean#L88-L89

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
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBG.decV_of_nice {S : Type} {Bs : B.RealPlaceData k ρ Wp Wq} {ε : ℝ} {x : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)}
    (hx : ∀ a, JC.NiceCoef Bs ε (x a)) : DecV x := by sorry
