-- Prove2me | Theorems.hex_6e.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_kap_eq
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.kap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:28.131074+00:00
-- url     : https://prove2.me/theorems/6efc4686-e215-50b2-ba2c-7ebdd79852b5
-- title:
--   BStar: kap eq
-- statement:
--   The BStar construction uses the kap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L357-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L357-L357

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_7d.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_eq
import Theorems.hex_6a.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_eq
import Theorems.hex_79.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_eq
import Theorems.hex_1e.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_eq
import Theorems.hex_7e.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_kap_eq
import Theorems.hex_63.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx4_kap_eq
import Theorems.hex_04.hex_51.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_eq
import Theorems.hex_80.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_eq
import Theorems.hex_5d.hex_d3.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_eq
import Theorems.hex_58.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_eq
import Theorems.hex_ae.hex_5b.Thm_Formalism_FourierDecayAlt_P_Wd10_kap_eq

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.kap_eq (g : M.Ty P → ℂ) : kap P (DQ P) g = Matrix.diagonal fun π => algebraMap ℂ (DQ P).Pr (g π) := by sorry
