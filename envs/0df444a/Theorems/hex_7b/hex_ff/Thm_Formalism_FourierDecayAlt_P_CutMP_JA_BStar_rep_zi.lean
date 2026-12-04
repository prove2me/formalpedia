-- Prove2me | Theorems.hex_7b.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_zi
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.rep_zi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:10:39.392278+00:00
-- url     : https://prove2.me/theorems/7bfff06b-b7a7-55a6-9cf3-5d29bab98e9f
-- title:
--   BStar: rep zi
-- statement:
--   The BStar construction uses the rep zi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L276-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L276-L278

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
variable {P} {L : LevelData (A P (DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.rep_zi (hz : L.ζi = ziA P (DQ P)) :
    L.ζi = Matrix.scalar (M.Ty P) ((DQ P).fnP ((DQ P).inv ((DQ P).x M.vz)) ((DQ P).inv ((DQ P).x M.vzb))) := by sorry
