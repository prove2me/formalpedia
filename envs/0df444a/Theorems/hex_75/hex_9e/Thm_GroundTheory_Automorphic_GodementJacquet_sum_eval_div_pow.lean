-- Prove2me | Theorems.hex_75.hex_9e.Thm_GroundTheory_Automorphic_GodementJacquet_sum_eval_div_pow
-- name    : GroundTheory.Automorphic.GodementJacquet.sum_eval_div_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:01:17.639974+00:00
-- url     : https://prove2.me/theorems/759eb24d-b7ad-53e1-8c0a-9316c732a6bd
-- title:
--   Godement Jacquet: sum eval div pow
-- statement:
--   The Godement Jacquet construction uses the sum eval div pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L432-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L432-L443

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.sum_eval_div_pow {ι : Type*} [Fintype ι] (N : ι → ℕ) (P : ι → ℂ[X]) (κ : ℂ) {x : ℂ}
    (hx : x ≠ 0) :
    κ * ∑ i, (P i).eval x / x ^ N i =
      (C κ * ∑ i, P i * X ^ (∑ j, N j - N i)).eval x / x ^ (∑ j, N j) := by sorry
