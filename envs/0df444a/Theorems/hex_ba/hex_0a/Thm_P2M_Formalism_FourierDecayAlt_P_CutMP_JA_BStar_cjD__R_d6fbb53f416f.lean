-- Prove2me | Theorems.hex_ba.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__R_d6fbb53f416f
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__R_d6fbb53f416f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:40:54.942617+00:00
-- url     : https://prove2.me/theorems/ba0a067c-2882-514a-8772-bf3ba73b7a87
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  R d6fbb53f416f: P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  R d6fbb53f416f
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  R d6fbb53f416f construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA BStar cj D  R d6fbb53f416f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L307-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L307-L309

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__R_d6fbb53f416f (hTT : 0 ≤ P.TT) : cjD P (βR P) = βRb P := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«BStar».«cjD_βR» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__R_d6fbb53f416f
