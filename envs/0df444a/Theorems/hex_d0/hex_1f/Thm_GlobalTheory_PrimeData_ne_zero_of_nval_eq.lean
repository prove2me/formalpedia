-- Prove2me | Theorems.hex_d0.hex_1f.Thm_GlobalTheory_PrimeData_ne_zero_of_nval_eq
-- name    : GlobalTheory.PrimeData.ne_zero_of_nval_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:54.437985+00:00
-- url     : https://prove2.me/theorems/d01f4849-a9e9-5800-8c8e-e565038587fa
-- title:
--   Prime Data: ne zero of nval eq
-- statement:
--   The Prime Data construction uses the ne zero of nval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FiniteDimensionalOfModel.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FiniteDimensionalOfModel.lean#L49-L53

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_27.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPoints
import Definitions.hex_56.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatementStatement
import Definitions.hex_7f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionAlt
import Definitions.hex_78.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionRatiosIntegral
import Definitions.hex_47.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RealPtNZOfCurveHyp
import Definitions.hex_f2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FiniteDimensionalOfModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PrimeData
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem GlobalTheory.PrimeData.ne_zero_of_nval_eq {T T' : CDVR} {e : ℕ} {x : T.Fr} {x' : T'.Fr} (hx : x ≠ 0)
    (h : nval T.V e x = nval T'.V e x') : x' ≠ 0 := by sorry
