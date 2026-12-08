-- Prove2me | Theorems.hex_92.hex_ce.Thm_GlobalTheory_CentreSmooth_contDiffOn_partial
-- name    : GlobalTheory.CentreSmooth.contDiffOn_partial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:10:20.185858+00:00
-- url     : https://prove2.me/theorems/92ce1a6b-029c-50a8-ae21-14be39d1c846
-- title:
--   Centre Smooth: cont Diff On partial
-- statement:
--   The Centre Smooth construction uses the cont Diff On partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L17-L29

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CentreSmooth
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set V}

theorem GlobalTheory.CentreSmooth.contDiffOn_partial (hU : IsOpen U) {K : V × V → ℂ} (hK : ContDiffOn ℝ ∞ K (U ×ˢ U))
    {w : V → V} (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (fun p : V × V => fderiv ℝ (fun x => K (x, p.2)) p.1 (w p.1)) (U ×ˢ U) := by sorry
