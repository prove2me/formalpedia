-- Prove2me | Theorems.hex_55.hex_76.Thm_Formalism_FourierDecayAlt_P_CutBP_germContAll_of
-- name    : Formalism.FourierDecayAlt.P.CutBP.germContAll_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:16:31.273795+00:00
-- url     : https://prove2.me/theorems/557672b0-8faf-5e8d-bd63-44acd59aef9c
-- title:
--   Cut BP: germ Cont All of
-- statement:
--   The Cut BP construction uses the germ Cont All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermContinuity.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermContinuity.lean#L55-L63

import Definitions.hex_e7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermParts
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_2d.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuity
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
open scoped ComplexConjugate ENNReal
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.germContAll_of (hR : RRBelowCpt) : GermContAll := by sorry
