-- Prove2me | Theorems.hex_94.hex_45.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_exists_smul_mem_e59cc50131dc
-- name    : P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_exists_smul_mem_e59cc50131dc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:53.999131+00:00
-- url     : https://prove2.me/theorems/94459830-fac2-5175-a244-fec8b346e263
-- title:
--   P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt exists smul mem e59cc50131dc: P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt exists smul mem e59cc50131dc
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt exists smul mem e59cc50131dc construction uses the P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt exists smul mem e59cc50131dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeModPrime.lean#L20-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeModPrime.lean#L20-L45

import Mathlib
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_c2.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeModPrime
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
open NumberField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory.Heights₂.Heights.DualLatticeModPrimeAlt
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_exists_smul_mem_e59cc50131dc (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (L : Submodule (𝓞 K) (Fin i → K)) {x : Fin i → K}
    (hx : x ∈ Submodule.span (locAt 𝔭) (L : Set (Fin i → K))) :
    ∃ s ∈ 𝔭.primeCompl, s • x ∈ L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualLatticeModPrimeAlt».«exists_smul_mem» := P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_exists_smul_mem_e59cc50131dc
