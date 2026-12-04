-- Prove2me | Theorems.hex_90.hex_b5.Thm_CompanionTheory_DM_mem_ccSmooth_iff
-- name    : CompanionTheory.DM.mem_ccSmooth_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:37:44.396482+00:00
-- url     : https://prove2.me/theorems/90b5bdf3-2422-5329-8380-09bedc9419d5
-- title:
--   DM: mem cc Smooth iff
-- statement:
--   The DM construction uses the mem cc Smooth iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/DixmierMalliavin/DixmierMalliavinFactorisationHolds.lean#L37-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/DixmierMalliavin/DixmierMalliavinFactorisationHolds.lean#L37-L58

import Definitions.hex_b3.hex_13.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_DixmierMalliavin_DecompDirection
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_65.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlueSmoothOfCompactSupportStatement
import Definitions.hex_cb.hex_fb.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_DixmierMalliavin_DixmierMalliavinFactorisationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.DM
open GroundTheory.Automorphic GroundTheory.Automorphic.IsExpLieAlgebra GlobalTheory.Orb
open scoped Manifold ContDiff Topology
open NormedSpace Set MeasureTheory Filter
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]

theorem CompanionTheory.DM.mem_ccSmooth_iff {H : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra H 𝔤) (f : H → ℂ) :
    f ∈ CcSmooth (fun x : H => ((x : 𝔸ˣ) : 𝔸)) ↔
      (letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ f) ∧ HasCompactSupport f := by sorry
