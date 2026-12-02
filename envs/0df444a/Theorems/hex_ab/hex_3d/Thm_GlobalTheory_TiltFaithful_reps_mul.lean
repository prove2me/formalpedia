-- Prove2me | Theorems.hex_ab.hex_3d.Thm_GlobalTheory_TiltFaithful_reps_mul
-- name    : GlobalTheory.TiltFaithful.reps_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:32:19.971311+00:00
-- url     : https://prove2.me/theorems/ab3d0676-b350-42fe-a380-f89f6326b8a7
-- title:
--   Tilt Faithful: reps mul
-- statement:
--   The Tilt Faithful construction uses the reps mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithful.lean#L38-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithful.lean#L38-L76

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjective
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
open GlobalTheory GlobalTheory.TiltFaithful

theorem GlobalTheory.TiltFaithful.reps_mul {G : Type*} [Group G] {H V U : Subgroup G} (hVH : V ≤ H) (hUV : U ≤ V)
    {S T : Finset G} (hS : Reps H V S) (hT : Reps V U T) :
    ∃ R : Finset G, Reps H U R ∧ ∀ {M : Type} [AddCommMonoid M] (f : G → M),
      ∑ r ∈ R, f r = ∑ s ∈ S, ∑ t ∈ T, f (s * t) := by sorry
