-- Prove2me | Theorems.hex_5f.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_two_mem_not_one_9d14a0ba7f26
-- name    : P2M_GroundTheory_Heights__Heights_LinPrimeExample_two_mem_not_one_9d14a0ba7f26
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:33:27.480059+00:00
-- url     : https://prove2.me/theorems/5f2bc6df-b4d3-592d-8131-2f6ed6f0e444
-- title:
--   P2 M Ground Theory Heights  Heights Lin Prime Example two mem not one 9d14a0ba7f26: P2 M Ground Theory Heights  Heights Lin Prime Example two mem not one 9d14a0ba7f26
-- statement:
--   The P2 M Ground Theory Heights  Heights Lin Prime Example two mem not one 9d14a0ba7f26 construction uses the P2 M Ground Theory Heights  Heights Lin Prime Example two mem not one 9d14a0ba7f26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLinear.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLinear.lean#L64-L73

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.LinPrimeExample

theorem P2M_GroundTheory_Heights__Heights_LinPrimeExample_two_mem_not_one_9d14a0ba7f26 : (C 2 : MRing (stackedBlocks Unit)) ∈
      linPrime (fun _ : Unit => (1 : ZMod 2)) (fun (_ : Unit) (_ : Fin 1) => (1 : ZMod 2)) ∧
    (1 : MRing (stackedBlocks Unit)) ∉
      linPrime (fun _ : Unit => (1 : ZMod 2)) (fun (_ : Unit) (_ : Fin 1) => (1 : ZMod 2)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinPrimeExample».«two_mem_not_one» := P2M_GroundTheory_Heights__Heights_LinPrimeExample_two_mem_not_one_9d14a0ba7f26
