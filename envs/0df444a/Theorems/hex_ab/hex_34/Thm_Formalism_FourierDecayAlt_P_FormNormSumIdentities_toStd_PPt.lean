-- Prove2me | Theorems.hex_ab.hex_34.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_toStd_PPt
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.toStd_PPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:34.902404+00:00
-- url     : https://prove2.me/theorems/ab34866d-475a-553d-a8e2-757205164e3d
-- title:
--   Form Norm Sum Identities: to Std PPt
-- statement:
--   The Form Norm Sum Identities construction uses the to Std PPt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L226-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L226-L239

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_af.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_qq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.toStd_PPt (r : ℕ) (g : ℝ) (b s : ℕ) (hb : 1 ≤ b) (hs : 2 ≤ s) (h : C.LPt) (hh : D.ptSize h = b - 1)
    (x Dc : ℂ) (j : Option ℂ) :
    D.toStd r g 1 (PPt s h x Dc j) = ptG (D.toStd r g 1 h) (s - 2) (qq r g b s x Dc j) := by sorry
