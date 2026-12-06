-- Prove2me | Theorems.hex_70.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolQuadAll_of
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfPolQuadAll_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:40:33.427484+00:00
-- url     : https://prove2.me/theorems/70b8e4cd-26c2-5402-8658-1b221745e149
-- title:
--   Cut BP: nf Pol Quad All of
-- statement:
--   The Cut BP construction uses the nf Pol Quad All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolQuad.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolQuad.lean#L11-L25

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Definitions.hex_f2.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.nfPolQuadAll_of (hMeas : TopDMeasCpt) (hApx : NFApxDomAll) : NFPolQuadAll := by sorry
