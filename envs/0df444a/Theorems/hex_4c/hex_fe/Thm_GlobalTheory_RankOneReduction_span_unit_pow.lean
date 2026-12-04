-- Prove2me | Theorems.hex_4c.hex_fe.Thm_GlobalTheory_RankOneReduction_span_unit_pow
-- name    : GlobalTheory.RankOneReduction.span_unit_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:00:29.164656+00:00
-- url     : https://prove2.me/theorems/4cfecb39-a9a5-5e55-a6f7-3707f62cd069
-- title:
--   Rank One Reduction: span unit pow
-- statement:
--   The Rank One Reduction construction uses the span unit pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankOneReductionFrobeniusPullbackEqShift.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankOneReductionFrobeniusPullbackEqShift.lean#L67-L72

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {m : ℕ}

theorem GlobalTheory.RankOneReduction.span_unit_pow (u : (k⟦X⟧)ˣ) (p : ℕ) (x : Vc k m) :
    Submodule.span k⟦X⟧ {((u : k⟦X⟧) * PowerSeries.X ^ p) • x} = Submodule.span k⟦X⟧ {vv k ^ (p : ℤ) • x} := by sorry
