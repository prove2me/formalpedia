-- Prove2me | Theorems.hex_ac.hex_1b.Thm_GroundTheory_Automorphic_GodementJacquet_iwasawa_transfer
-- name    : GroundTheory.Automorphic.GodementJacquet.iwasawa_transfer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:12:53.519129+00:00
-- url     : https://prove2.me/theorems/ac1bf5b5-5bc7-5585-b329-b36336999cc9
-- title:
--   Godement Jacquet: iwasawa transfer
-- statement:
--   The Godement Jacquet construction uses the iwasawa transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInduced.lean#L36-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInduced.lean#L36-L103

import Mathlib
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}

theorem GroundTheory.Automorphic.GodementJacquet.iwasawa_transfer (μG : Measure (GL (Fin n) F)) [μG.IsHaarMeasure]
    (μP : Measure (blockUpper F n β)) [μP.IsHaarMeasure] (r : ℕ)
    [Fintype (integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n))] :
    ∃ C : ℂ, ∀ f : GL (Fin n) F → ℂ, Continuous f →
      (∀ g, ∀ k ∈ congruenceSubgroup F n r, f (g * k) = f g) →
      (∀ q : integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n),
        Integrable (fun p : blockUpper F n β =>
          f ((p : GL (Fin n) F) * ((q.out : integralGL F n) : GL (Fin n) F))) μP) →
      Integrable f μG ∧ ∫ g, f g ∂μG = C * ∑ q : integralGL F n ⧸
        (congruenceSubgroup F n r).subgroupOf (integralGL F n),
          ∫ p, f ((p : GL (Fin n) F) * ((q.out : integralGL F n) : GL (Fin n) F)) ∂μP := by sorry
