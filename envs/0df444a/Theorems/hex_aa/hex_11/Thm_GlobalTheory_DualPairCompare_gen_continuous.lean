-- Prove2me | Theorems.hex_aa.hex_11.Thm_GlobalTheory_DualPairCompare_gen_continuous
-- name    : GlobalTheory.DualPairCompare.gen_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:55:43.757905+00:00
-- url     : https://prove2.me/theorems/aa117852-55ab-5dd2-b5b4-1ea936aeaa48
-- title:
--   Dual Pair Compare: gen continuous
-- statement:
--   The Dual Pair Compare construction uses the gen continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L77-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L77-L93

import Mathlib
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfIsTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke
variable {M N : Type} [AddCommGroup M] [TopologicalSpace M] [AddCommGroup N] [TopologicalSpace N]

theorem GlobalTheory.DualPairCompare.gen_continuous [IsTopologicalAddGroup M] {A : Type} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (ψ : AddChar A ℂ) (hψ : Continuous ψ) (s : M → M → A)
    (hs : Continuous fun p : M × M => s p.1 p.2) (R : M →+ M) (hR : Continuous R) (U : AddSubgroup M)
    (hU : IsOpen (U : Set M)) (g : M → ℂ) (h1 : ∀ w, Continuous fun d => g (w + R d))
    (h2 : ∀ d, d - R d ∈ U → ∀ x, ψ (s x (d - R d)) * g (x + (d - R d)) = g x) : Continuous g := by sorry
