-- Prove2me | Theorems.hex_d2.hex_92.Thm_GlobalTheory_PrimLift_SphericalEisensteinCover_continuous_proj
-- name    : GlobalTheory.PrimLift.SphericalEisensteinCover.continuous_proj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:23.892878+00:00
-- url     : https://prove2.me/theorems/d29204a8-2627-4991-bfb6-9aa702ce46a8
-- title:
--   Spherical Eisenstein Cover: continuous proj
-- statement:
--   The Spherical Eisenstein Cover construction uses the continuous proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCoveringMap.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCoveringMap.lean#L20-L38

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_f0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PrimLift
open GlobalTheory GlobalTheory.PrimLift GlobalTheory.PrimLift.SphericalEisensteinCover
variable {X : Type} [TopologicalSpace X] {P : Set X → (X → ℂ) → Prop}

theorem GlobalTheory.PrimLift.SphericalEisensteinCover.continuous_proj
    (hopen : ∀ O f, P O f → IsOpen O)
    (hmono : ∀ O O' f, P O f → IsOpen O' → O' ⊆ O → P O' f)
    (hadd : ∀ O f (c : ℂ), P O f → P O (fun y => f y + c))
    (hcov : ∀ x, ∃ O f, x ∈ O ∧ P O f) :
    Continuous (Etale.proj P) := by sorry
