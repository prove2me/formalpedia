-- Prove2me | Theorems.hex_89.hex_b2.Thm_GlobalTheory_HeightDefinite_Ties_exists_unit_of_vV_eq_zero
-- name    : GlobalTheory.HeightDefinite.Ties.exists_unit_of_vV_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:26:29.16118+00:00
-- url     : https://prove2.me/theorems/89b2fd44-bbbb-54c0-a6c3-46423a678906
-- title:
--   Ties: exists unit of v V eq zero
-- statement:
--   The Ties construction uses the exists unit of v V eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdTiesOfPins.lean#L64-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdTiesOfPins.lean#L64-L93

import Mathlib
import Definitions.hex_76.hex_80.Def_Formalism_LocalToGlobal_ProjectiveLattices_NumericalH1Condition
import Definitions.hex_03.hex_9c.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeightF1OfData
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_7b.hex_2f.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotOverAndTriv
import Definitions.hex_5f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrameShiftFrShFin
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapFgTrdeg
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrdTiesOfPins
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightDefinite GlobalTheory.HeightDefinite.Ties
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj

theorem GlobalTheory.HeightDefinite.Ties.exists_unit_of_vV_eq_zero (T : CDVR) {x : T.Fr} (hx : x ≠ 0) (h0 : vV T.V x = 0) :
    ∃ u : T.Vˣ, algebraMap T.V T.Fr (u : T.V) = x := by sorry
