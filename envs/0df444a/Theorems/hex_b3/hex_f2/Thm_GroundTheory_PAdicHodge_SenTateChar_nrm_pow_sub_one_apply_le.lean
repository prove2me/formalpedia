-- Prove2me | Theorems.hex_b3.hex_f2.Thm_GroundTheory_PAdicHodge_SenTateChar_nrm_pow_sub_one_apply_le
-- name    : GroundTheory.PAdicHodge.SenTateChar.nrm_pow_sub_one_apply_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:22:12.977365+00:00
-- url     : https://prove2.me/theorems/b3f267b8-d06e-55c8-8e0b-48544e7b34dd
-- title:
--   Sen Tate Char: nrm pow sub one apply le
-- statement:
--   The Sen Tate Char construction uses the nrm pow sub one apply le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharStep.lean#L202-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharStep.lean#L202-L217

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]
variable (M M' : IntermediateField K (PadicAlgCl p)) (hMM' : M ≤ M') [FiniteDimensional K M']
  {τ : Gal(PadicAlgCl p/K)} (hτM : τ ∈ M.fixingSubgroup)
  (hτp : τ ^ p ∈ M'.fixingSubgroup) (hτ1 : τ ∉ M'.fixingSubgroup)
  (hgen : ∀ σ ∈ M.fixingSubgroup, ∃ j : ℕ, ∀ y ∈ M', σ y = (τ ^ j) y)
variable {M M'} {hMM'}
omit [FiniteDimensional K M']

theorem GroundTheory.PAdicHodge.SenTateChar.nrm_pow_sub_one_apply_le (τ : Gal(PadicAlgCl p/K)) (hτM' : ∀ z ∈ M', τ z ∈ M') {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ∀ z ∈ M', nrm K (τ z - z) ≤ ρ * nrm K z) {y : PadicAlgCl p} (hy : y ∈ M') (i : ℕ) :
    (((τ.toLinearMap : Module.End K (PadicAlgCl p)) - 1) ^ i) y ∈ M' ∧
      nrm K ((((τ.toLinearMap : Module.End K (PadicAlgCl p)) - 1) ^ i) y) ≤ ρ ^ i * nrm K y := by sorry
