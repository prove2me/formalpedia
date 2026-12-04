-- Prove2me | Theorems.hex_80.hex_42.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Rb_23668f521354
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Rb_23668f521354
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:46:17.313692+00:00
-- url     : https://prove2.me/theorems/804257ec-6451-4dc3-8e17-746f6e7f5f4a
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  Rb 23668f521354: P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  Rb 23668f521354
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  Rb 23668f521354 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  Rb 23668f521354 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L313-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L313-L313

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Rb_23668f521354 (hTT : 0 ≤ P.TT) : cjD P (βRb P) = βR P := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«BStar».«cjD_βRb» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Rb_23668f521354
