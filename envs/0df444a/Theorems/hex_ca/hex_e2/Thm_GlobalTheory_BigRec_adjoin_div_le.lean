-- Prove2me | Theorems.hex_ca.hex_e2.Thm_GlobalTheory_BigRec_adjoin_div_le
-- name    : GlobalTheory.BigRec.adjoin_div_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:52:23.686092+00:00
-- url     : https://prove2.me/theorems/cae2c3da-a6df-572e-b891-6a5995d3f394
-- title:
--   Big Rec: adjoin div le
-- statement:
--   The Big Rec construction uses the adjoin div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IndependentDifferentialsRatiosOfTrdegValues.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IndependentDifferentialsRatiosOfTrdegValues.lean#L14-L24

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_f2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_TrdegAdjoinEqIffExistsLinearIndependentD
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndependentDifferentialsRatiosOfTrdegValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
open GlobalTheory GlobalTheory.BigRec

theorem GlobalTheory.BigRec.adjoin_div_le {K F κ : Type} [Field K] [Field F] [Algebra K F] (a : κ → F) (p q : κ) (hq : a q ≠ 0) :
    IntermediateField.adjoin K (Set.range fun k => a k / a p) ≤
      IntermediateField.adjoin K (Set.range fun k => a k / a q) := by sorry
