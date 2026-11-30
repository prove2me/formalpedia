-- Prove2me | Theorems.hex_da.hex_f5.Thm_GroundTheory_Automorphic_conjBase_mul_self_algebraMap_mul
-- name    : GroundTheory.Automorphic.conjBase_mul_self_algebraMap_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:15.74007+00:00
-- url     : https://prove2.me/theorems/daf5b5bb-ad05-5384-83a2-796582b53c30
-- title:
--   Automorphic: conj Base mul self algebra Map mul
-- statement:
--   The Automorphic construction uses the conj Base mul self algebra Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L452-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L452-L461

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
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
omit [NumberField K]

theorem GroundTheory.Automorphic.conjBase_mul_self_algebraMap_mul (ω : K) (e : E) :
    conjBase K E K (algebraMap K (K ⊗[K] E) ω * (1 ⊗ₜ[K] e)) *
        (algebraMap K (K ⊗[K] E) ω * (1 ⊗ₜ[K] e)) =
      algebraMap K (K ⊗[K] E) (ω ^ 2 * Algebra.norm K e) := by sorry
