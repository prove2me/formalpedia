-- Prove2me | Theorems.hex_83.hex_b4.Thm_GlobalTheory_RealPeriodCocycle_differentiableOn_guichard
-- name    : GlobalTheory.RealPeriodCocycle.differentiableOn_guichard
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:22.12213+00:00
-- url     : https://prove2.me/theorems/83b45cfd-c91b-4d86-b30f-f87309cf401f
-- title:
--   Real Period Cocycle: differentiable On guichard
-- statement:
--   The Real Period Cocycle construction uses the differentiable On guichard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L214-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L214-L239

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle

theorem GlobalTheory.RealPeriodCocycle.differentiableOn_guichard {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {X : Set V} (hX : IsOpen X) {F : V × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (X ×ˢ Set.univ)) {l : V → ℂ} (hl : Differentiable ℂ l) :
    DifferentiableOn ℂ (fun x => guichard (fun ζ => F (x, ζ)) (l x)) X := by sorry
