-- Prove2me | Theorems.hex_92.hex_7a.Thm_GlobalTheory_ClassFin_exists_rat_idempotent_of_stable
-- name    : GlobalTheory.ClassFin.exists_rat_idempotent_of_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:06:48.767253+00:00
-- url     : https://prove2.me/theorems/927a07bb-b1f8-4f01-a608-8bd8c3463e19
-- title:
--   Class Fin: exists rat idempotent of stable
-- statement:
--   The Class Fin construction uses the exists rat idempotent of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatIdempotentOfAutStableSubspace.lean#L9-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatIdempotentOfAutStableSubspace.lean#L9-L85

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_31.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisStableSubmoduleLeSpanRationalStatement
import Definitions.hex_d9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentOfAutStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.exists_rat_idempotent_of_stable (ι : Type) [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ι → ℂ))
    (hW : ∀ σ : ℂ ≃+* ℂ, ∀ v ∈ W, (fun i => σ (v i)) ∈ W) :
    ∃ e : Matrix ι ι ℚ, e * e = e ∧ ∀ v, v ∈ W ↔ e.map (algebraMap ℚ ℂ) *ᵥ v = v := by sorry
