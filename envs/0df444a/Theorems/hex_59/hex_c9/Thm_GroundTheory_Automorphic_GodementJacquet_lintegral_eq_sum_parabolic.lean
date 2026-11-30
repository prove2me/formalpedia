-- Prove2me | Theorems.hex_59.hex_c9.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_eq_sum_parabolic
-- name    : GroundTheory.Automorphic.GodementJacquet.lintegral_eq_sum_parabolic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:01:10.686395+00:00
-- url     : https://prove2.me/theorems/59c92699-21b7-531e-a09a-137c83340ea1
-- title:
--   Godement Jacquet: lintegral eq sum parabolic
-- statement:
--   The Godement Jacquet construction uses the lintegral eq sum parabolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L350-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L350-L383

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
omit [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.lintegral_eq_sum_parabolic [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    (μG : Measure (GL (Fin n) F)) [μG.IsHaarMeasure]
    (μP : Measure (blockUpper F n β)) [μP.IsHaarMeasure]
    (μK : Measure (integralGL F n)) [μK.IsHaarMeasure] {r : ℕ}
    [Fintype (integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n))]
    {h : GL (Fin n) F → ℝ≥0∞} (hh : Measurable h)
    (hr : ∀ g, ∀ k ∈ congruenceSubgroup F n r, h (g * k) = h g) :
    μG (integralGL F n) * (μK ((congruenceSubgroup F n r).subgroupOf (integralGL F n)) *
      ∑ q : integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n),
        ∫⁻ p, h ((p : GL (Fin n) F) * ((q.out : integralGL F n) : GL (Fin n) F)) ∂μP) =
      μP (Subtype.val ⁻¹' (integralGL F n : Set (GL (Fin n) F))) * μK Set.univ *
        ∫⁻ g, h g ∂μG := by sorry
