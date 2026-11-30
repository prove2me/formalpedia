-- Prove2me | Theorems.hex_c7.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_rhoDual_eq_a570889ed6f6
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_rhoDual_eq_a570889ed6f6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:11.033901+00:00
-- url     : https://prove2.me/theorems/c7eb2cee-98c3-52e1-8673-d8fc1a7e67cf
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Residue Exists rho Dual eq a570889ed6f6: P2 M Ground Theory Heights  Heights Stacked Exceptional Residue Exists rho Dual eq a570889ed6f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Residue Exists rho Dual eq a570889ed6f6 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Residue Exists rho Dual eq a570889ed6f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcResidueExists.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcResidueExists.lean#L101-L106

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalResidueExists
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_rhoDual_eq_a570889ed6f6 (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {φc : Fin i → K} (hc : φc ∈ dualLattice F') (hc' : φc ∉ dualLattice F) (φ : dualLattice F') (l : 𝓞 K)
    (h : (φ : Fin i → K) - algebraMap (𝓞 K) K l • φc ∈ dualLattice F) :
    rhoDual hlt hcov hc hc' φ = Ideal.Quotient.mk _ l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalResidueExists».«rhoDual_eq» := P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_rhoDual_eq_a570889ed6f6
