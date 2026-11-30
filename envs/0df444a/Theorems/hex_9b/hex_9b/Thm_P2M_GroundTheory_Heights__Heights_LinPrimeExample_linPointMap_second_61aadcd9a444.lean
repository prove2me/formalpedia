-- Prove2me | Theorems.hex_9b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444
-- name    : P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:53.473173+00:00
-- url     : https://prove2.me/theorems/9b9b7e03-e347-5570-942c-55d6f6b171bb
-- title:
--   P2 M Ground Theory Heights  Heights Lin Prime Example lin Point Map second 61aadcd9a444: P2 M Ground Theory Heights  Heights Lin Prime Example lin Point Map second 61aadcd9a444
-- statement:
--   The P2 M Ground Theory Heights  Heights Lin Prime Example lin Point Map second 61aadcd9a444 construction uses the P2 M Ground Theory Heights  Heights Lin Prime Example lin Point Map second 61aadcd9a444 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLinear.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLinear.lean#L58-L60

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

theorem P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444 {T : Type} [Fintype T] {k : Type} [Field k] {n : ℕ} (α : T → k) (M : T → Fin n → k)
    (t : T) : linPointMap α M (graphSecond t) = ∑ j, C (M t j) * X (some j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinPrimeExample».«linPointMap_second» := P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444
