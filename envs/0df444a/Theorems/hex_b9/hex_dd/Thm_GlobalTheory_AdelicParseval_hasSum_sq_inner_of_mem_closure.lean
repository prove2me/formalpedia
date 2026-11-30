-- Prove2me | Theorems.hex_b9.hex_dd.Thm_GlobalTheory_AdelicParseval_hasSum_sq_inner_of_mem_closure
-- name    : GlobalTheory.AdelicParseval.hasSum_sq_inner_of_mem_closure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:08:25.587767+00:00
-- url     : https://prove2.me/theorems/b9ddcc77-7d35-58a4-b6c4-afa2aa190374
-- title:
--   Adelic Parseval: has Sum sq inner of mem closure
-- statement:
--   The Adelic Parseval construction uses the has Sum sq inner of mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParsevalContinuousPeriodicAdelicRationalQuotient.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParsevalContinuousPeriodicAdelicRationalQuotient.lean#L13-L42

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_d2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralFundamentalDomainEqMassMulAverage
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariant
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Definitions.hex_cc.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotient
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.AdelicParseval

theorem GlobalTheory.AdelicParseval.hasSum_sq_inner_of_mem_closure {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : A → H} (hv : Orthonormal ℂ v) {x : H}
    (hx : x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    HasSum (fun a => ‖inner ℂ (v a) x‖ ^ 2) (‖x‖ ^ 2) := by sorry
