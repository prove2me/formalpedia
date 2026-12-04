-- Prove2me | Theorems.hex_b5.hex_08.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fm_gen
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fm_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:46.147477+00:00
-- url     : https://prove2.me/theorems/b508b654-5d17-58c6-b88a-822e7a5cd102
-- title:
--   BStar: fm gen
-- statement:
--   The BStar construction uses the fm gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L366-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L366-L421

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fm_gen (hTT : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) {x : A P (DQ P)} (hx : x ∈ bddSet P L) :
    FM P x ∧ star x ∈ bddSet P L := by sorry
