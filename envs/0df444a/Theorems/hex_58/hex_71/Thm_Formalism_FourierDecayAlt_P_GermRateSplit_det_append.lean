-- Prove2me | Theorems.hex_58.hex_71.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_det_append
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.det_append
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:17.451101+00:00
-- url     : https://prove2.me/theorems/587181d5-a20a-5b76-8efd-b0b36d47e861
-- title:
--   Germ Rate Split: det append
-- statement:
--   The Germ Rate Split construction uses the det append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L305-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L305-L307

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.GermRateSplit.det_append (H L : C.LPt) :
    (D.ptMatN (H ++ L) (D.ptSize H + D.ptSize L)).det = (D.ptMatN H (D.ptSize H)).det * (D.ptMatN L (D.ptSize L)).det := by sorry
