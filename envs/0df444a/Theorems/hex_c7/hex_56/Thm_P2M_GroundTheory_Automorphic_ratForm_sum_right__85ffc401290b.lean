-- Prove2me | Theorems.hex_c7.hex_56.Thm_P2M_GroundTheory_Automorphic_ratForm_sum_right__85ffc401290b
-- name    : P2M_GroundTheory_Automorphic_ratForm_sum_right__85ffc401290b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:50.276422+00:00
-- url     : https://prove2.me/theorems/c7563de9-6c47-5aac-bed8-885746769d38
-- title:
--   P2 M Ground Theory Automorphic rat Form sum right  85ffc401290b: P2 M Ground Theory Automorphic rat Form sum right  85ffc401290b
-- statement:
--   The P2 M Ground Theory Automorphic rat Form sum right  85ffc401290b construction uses the P2 M Ground Theory Automorphic rat Form sum right  85ffc401290b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L314-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L314-L323

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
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
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
omit [DecidableEq ι]

theorem P2M_GroundTheory_Automorphic_ratForm_sum_right__85ffc401290b {ι' : Type*} (θ : K) (s : Finset ι') (x : ι → K ⊗[K] E)
    (v : ι' → ι → K ⊗[K] E) : ratForm H θ x (∑ i ∈ s, v i) = ∑ i ∈ s, ratForm H θ x (v i) := by sorry

alias «GroundTheory».«Automorphic».«ratForm_sum_right'» := P2M_GroundTheory_Automorphic_ratForm_sum_right__85ffc401290b
