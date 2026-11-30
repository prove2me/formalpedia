-- Prove2me | Theorems.hex_4b.hex_04.Thm_GroundTheory_Automorphic_Parabolic_isSupercuspidal_iff_isCompactModCenter
-- name    : GroundTheory.Automorphic.Parabolic.isSupercuspidal_iff_isCompactModCenter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T13:03:54.630474+00:00
-- url     : https://prove2.me/theorems/4b041588-c2ae-56a3-bf19-5547bbd51b9b
-- title:
--   Parabolic: is Supercuspidal iff is Compact Mod Center
-- statement:
--   The Parabolic construction uses the is Supercuspidal iff is Compact Mod Center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SupercuspidalCoefficients.lean#L397-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SupercuspidalCoefficients.lean#L397-L401

import Mathlib
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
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
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}

theorem GroundTheory.Automorphic.Parabolic.isSupercuspidal_iff_isCompactModCenter [π.IsIrreducible] (hπ : IsSmooth π) :
    IsSupercuspidal π ↔ ∀ v : V, ∀ f ∈ smoothVectors (Representation.dual π),
      IsCompactModCenter (matrixCoeff π v f) := by sorry
