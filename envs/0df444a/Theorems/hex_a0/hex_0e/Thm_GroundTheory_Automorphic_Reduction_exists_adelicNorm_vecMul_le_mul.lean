-- Prove2me | Theorems.hex_a0.hex_0e.Thm_GroundTheory_Automorphic_Reduction_exists_adelicNorm_vecMul_le_mul
-- name    : GroundTheory.Automorphic.Reduction.exists_adelicNorm_vecMul_le_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:22.071832+00:00
-- url     : https://prove2.me/theorems/a00e62c7-9924-5afe-a2fe-eaa972a9775d
-- title:
--   Reduction: exists adelic Norm vec Mul le mul
-- statement:
--   The Reduction construction uses the exists adelic Norm vec Mul le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L18-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L18-L69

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

theorem GroundTheory.Automorphic.Reduction.exists_adelicNorm_vecMul_le_mul {C : Set (AdelicGLn.AdelicGL K n)} (hC : IsCompact C) :
    ∃ P : ℝ, 0 < P ∧ ∀ g ∈ C, ∀ y : Fin n → 𝔸[K], HasFiniteContent y →
      adelicNorm (y ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K])) ≤ P * adelicNorm y := by sorry
