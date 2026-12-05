-- Prove2me | Theorems.hex_ba.hex_77.Thm_GlobalTheory_Shares_Model_archAt_empty_of_rho_zero
-- name    : GlobalTheory.Shares.Model.archAt_empty_of_rho_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:44:55.251277+00:00
-- url     : https://prove2.me/theorems/ba77dc58-bd61-55d9-9727-256659901a94
-- title:
--   Model: arch At empty of rho zero
-- statement:
--   The Model construction uses the arch At empty of rho zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L574-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L574-L580

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn

theorem GlobalTheory.Shares.Model.archAt_empty_of_rho_zero {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) {N : ℕ} {wL wF : WeightFamilies.Wt D j}
    (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (CR Tt c : ℝ) (h0 : WeightFamilies.rho D j = 0)
    (k : (T.U j T.σ₀).Comp) : IsEmpty (ArchAt h j w wF Tn (WeightFamilies.c1 D CR Tt c j)) := by sorry
