-- Prove2me | Theorems.hex_78.hex_6c.Thm_GlobalTheory_CompanionTheory_EpConvB_sum_prod_le
-- name    : GlobalTheory.CompanionTheory.EpConvB.sum_prod_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:43:45.359067+00:00
-- url     : https://prove2.me/theorems/786c1c3f-99ec-5bd4-bd80-051525c0d34c
-- title:
--   Ep Conv B: sum prod le
-- statement:
--   The Ep Conv B construction uses the sum prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L373-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L373-L409

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpConvB.sum_prod_le {f : K → ℝ} (hf : ∀ a, 0 ≤ f a) (hs : Summable f) {i : ι} (F : Finset (ι → K))
    (hF : ∀ ν ∈ F, ν i = 1) :
    ∑ ν ∈ F, ∏ j, f (ν j) ≤ f 1 * (∑' a, f a) ^ (Fintype.card ι - 1) := by sorry
