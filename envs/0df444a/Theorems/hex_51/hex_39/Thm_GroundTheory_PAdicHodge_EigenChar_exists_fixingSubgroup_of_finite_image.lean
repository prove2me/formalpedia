-- Prove2me | Theorems.hex_51.hex_39.Thm_GroundTheory_PAdicHodge_EigenChar_exists_fixingSubgroup_of_finite_image
-- name    : GroundTheory.PAdicHodge.EigenChar.exists_fixingSubgroup_of_finite_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:51.716132+00:00
-- url     : https://prove2.me/theorems/513902e2-1098-59d7-ba8f-f1016f61757d
-- title:
--   Eigen Char: exists fixing Subgroup of finite image
-- statement:
--   The Eigen Char construction uses the exists fixing Subgroup of finite image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenChar.lean#L75-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenChar.lean#L75-L87

import Mathlib
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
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
open GroundTheory.PAdicHodge.EigenChar
open GroundTheory.LocalField EigenWitt
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.EigenChar.exists_fixingSubgroup_of_finite_image (ψ : Gal(PadicAlgCl p/K) →* ℚ_[p]ˣ) (hψ : Continuous ψ)
    (S : Set Gal(PadicAlgCl p/K)) (hfin : (ψ '' S).Finite) :
    ∃ E : IntermediateField K (PadicAlgCl p), FiniteDimensional K E ∧
      ∀ σ ∈ E.fixingSubgroup, σ ∈ S → ψ σ = 1 := by sorry
