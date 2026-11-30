-- Prove2me | Theorems.hex_c7.hex_ef.Thm_GlobalTheory_IsIdealClassPoint_exists_lattice_eq
-- name    : GlobalTheory.IsIdealClassPoint.exists_lattice_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:18.302273+00:00
-- url     : https://prove2.me/theorems/c7ef8fee-4a86-4f7a-ab7c-c72b9713fc2d
-- title:
--   Is Ideal Class Point: exists lattice eq
-- statement:
--   The Is Ideal Class Point construction uses the exists lattice eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LogPiSubMeanLogLatticeNormDisc.lean#L10-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LogPiSubMeanLogLatticeNormDisc.lean#L10-L53

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_42.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogCovolumeEqMeanClassGroup
import Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LogPiSubMeanLogLatticeNormDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped nonZeroDivisors UpperHalfPlane
open GlobalTheory

theorem GlobalTheory.IsIdealClassPoint.exists_lattice_eq {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
    {𝔟 : (Ideal (𝓞 K))⁰} {τ : ℍ} (hτ : IsIdealClassPoint σ (ClassGroup.mk0 𝔟) τ)
    {P : PeriodPair} (hP : ∀ z, z ∈ P.lattice ↔ ∃ a ∈ (𝔟 : Ideal (𝓞 K)), z = σ (a : K)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ x, x ∈ P.lattice ↔ ∃ m n : ℤ, a * (m * (τ : ℂ) + n) = x := by sorry
