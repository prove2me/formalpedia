-- Prove2me | Theorems.hex_a8.hex_08.Thm_Formalism_FourierDecayAlt_P_PBFV_dmin_one
-- name    : Formalism.FourierDecayAlt.P.PBFV.dmin_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:39.059496+00:00
-- url     : https://prove2.me/theorems/a8088fb6-292d-5ee6-bae6-8dae561cd1d7
-- title:
--   PBFV: dmin one
-- statement:
--   The PBFV construction uses the dmin one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBFVnice.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBFVnice.lean#L125-L129

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBFV
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBFV.dmin_one (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mat k r) (h : 1 < r + 2) :
    Dmin k r z z' g ⟨1, h⟩ = herm (Hpk k r) (g *ᵥ fvec k r z' 0) (fvec k r z 0) := by sorry
