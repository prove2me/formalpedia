-- Prove2me | Theorems.hex_99.hex_5b.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm__R_74c1475bf237
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm__R_74c1475bf237
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:41.662639+00:00
-- url     : https://prove2.me/theorems/995bfee6-17b3-52b1-aa1f-30a400e91313
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA BStar norm  R 74c1475bf237: P2 M Formalism Fourier Decay Alt P Cut MP JA BStar norm  R 74c1475bf237
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA BStar norm  R 74c1475bf237 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA BStar norm  R 74c1475bf237 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L327-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L327-L333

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
variable {P}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm__R_74c1475bf237 (hTT : 0 ≤ P.TT) (q : Qp P.r P.TT) : ‖evD P q (βR P)‖ ≤ 1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«BStar».«norm_βR» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm__R_74c1475bf237
