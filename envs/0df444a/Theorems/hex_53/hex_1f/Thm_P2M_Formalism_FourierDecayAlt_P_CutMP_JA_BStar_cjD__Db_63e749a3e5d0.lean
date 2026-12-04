-- Prove2me | Theorems.hex_53.hex_1f.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Db_63e749a3e5d0
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Db_63e749a3e5d0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:01.375195+00:00
-- url     : https://prove2.me/theorems/531f2450-fdc6-5e8c-be3a-419b6c4908ee
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  Db 63e749a3e5d0: P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  Db 63e749a3e5d0
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  Db 63e749a3e5d0 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  Db 63e749a3e5d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L311-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L311-L311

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Db_63e749a3e5d0 (hTT : 0 ≤ P.TT) : cjD P (βDb P) = βD P := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«BStar».«cjD_βDb» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Db_63e749a3e5d0
