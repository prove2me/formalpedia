-- Prove2me | Theorems.hex_67.hex_12.Thm_GlobalTheory_CompanionTheory_EpConvB_theta_bound
-- name    : GlobalTheory.CompanionTheory.EpConvB.theta_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:47:18.795157+00:00
-- url     : https://prove2.me/theorems/67123094-cb02-514d-9ab5-34d3ae3e20c6
-- title:
--   Ep Conv B: theta bound
-- statement:
--   The Ep Conv B construction uses the theta bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L294-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L294-L345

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

theorem GlobalTheory.CompanionTheory.EpConvB.theta_bound (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {A : ℕ} (hA : Module.finrank ℚ K < A) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : IdeleGroup K,
      Summable (fun a : K ↦ adeleWeight L A ((t : 𝔸[K]) * algebraMap K 𝔸[K] a)) ∧
      ∑' a : K, adeleWeight L A ((t : 𝔸[K]) * algebraMap K 𝔸[K] a) ≤
        c * (1 + ((ideleModule K t : ℝ))⁻¹) := by sorry
