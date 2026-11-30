-- Prove2me | Theorems.hex_86.hex_aa.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_eq_one_of_mem_integralGL
-- name    : GroundTheory.Automorphic.AutomorphicForm.locHeight_eq_one_of_mem_integralGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:15:38.198295+00:00
-- url     : https://prove2.me/theorems/86aa1dfd-a451-5636-82d2-c7ed93461821
-- title:
--   Automorphic Form: loc Height eq one of mem integral GL
-- statement:
--   The Automorphic Form construction uses the loc Height eq one of mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L127-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean#L127-L133

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.locHeight_eq_one_of_mem_integralGL {v : HeightOneSpectrum (𝓞 K)}
    {g : GL (Fin n) (v.adicCompletion K)}
    (hg : g ∈ GLnLocal.integralGL (v.adicCompletion K) n) : locHeight g = 1 := by sorry
