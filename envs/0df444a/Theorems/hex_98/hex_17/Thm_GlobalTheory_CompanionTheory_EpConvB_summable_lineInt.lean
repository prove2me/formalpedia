-- Prove2me | Theorems.hex_98.hex_17.Thm_GlobalTheory_CompanionTheory_EpConvB_summable_lineInt
-- name    : GlobalTheory.CompanionTheory.EpConvB.summable_lineInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:43:51.300646+00:00
-- url     : https://prove2.me/theorems/9817dd55-c0b0-5fb5-bf37-94d35579c309
-- title:
--   Ep Conv B: summable line Int
-- statement:
--   The Ep Conv B construction uses the summable line Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L465-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L465-L504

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

theorem GlobalTheory.CompanionTheory.EpConvB.summable_lineInt {L : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {A : ℕ} {x c : ℝ} (hx : 1 < x) (hc : 0 ≤ c)
    (hI₁ : Integrable (fun t : IdeleGroup K ↦ adeleWeight L A (t : 𝔸[K]) * (ideleModule K t : ℝ) ^ x)
      (ideleMeasure K))
    (hI₂ : Integrable (fun t : IdeleGroup K ↦ adeleWeight L A (t : 𝔸[K]) *
      (ideleModule K t : ℝ) ^ (x - ((Fintype.card ι - 1 : ℕ) : ℝ))) (ideleMeasure K))
    (hθ : ∀ t : IdeleGroup K, Summable (fun a : K ↦ tw L A t a) ∧
      ∑' a : K, tw L A t a ≤ c * (1 + ((ideleModule K t : ℝ))⁻¹)) (i : ι) :
    Summable fun ν : ι → K ↦ if ν i = 1 then lineInt L A x ν else 0 := by sorry
