-- Prove2me | Theorems.hex_5a.hex_b6.Thm_GroundTheory_Automorphic_Reduction_isCompact_closure_mk_image_iff
-- name    : GroundTheory.Automorphic.Reduction.isCompact_closure_mk_image_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:14.734479+00:00
-- url     : https://prove2.me/theorems/5ab62765-1093-5722-a127-c0b8d538775f
-- title:
--   Reduction: is Compact closure mk image iff
-- statement:
--   The Reduction construction uses the is Compact closure mk image iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L348-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L348-L387

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.isCompact_closure_mk_image_iff {Y : Set (normOneGL K n)} :
    IsCompact (closure (RightCosetSpace.mk (rationalGLOne K n) '' Y)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Y, ∀ x : Fin n → K, x ≠ 0 →
        ε ≤ height (g : AdelicGLn.AdelicGL K n) x := by sorry
