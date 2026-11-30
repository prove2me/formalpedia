-- Prove2me | Theorems.hex_ca.hex_d7.Thm_GlobalTheory_SW_KernSum_Tame_of_le_max
-- name    : GlobalTheory.SW.KernSum.Tame.of_le_max
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:49:43.69724+00:00
-- url     : https://prove2.me/theorems/cad79cb8-a34e-5ec2-8966-8bc55e99db8f
-- title:
--   Tame: of le max
-- statement:
--   The Tame construction uses the of le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L18-L29

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {ι : Type} {a : ι → ℝ}

theorem GlobalTheory.SW.KernSum.Tame.of_le_max (ha : ∀ i, 0 ≤ a i) {x y z : ι → ℝ} (hx : Tame a x) (hy : Tame a y)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ i, z i ≤ k * x i ∨ z i ≤ k * y i) : Tame a z := by sorry
