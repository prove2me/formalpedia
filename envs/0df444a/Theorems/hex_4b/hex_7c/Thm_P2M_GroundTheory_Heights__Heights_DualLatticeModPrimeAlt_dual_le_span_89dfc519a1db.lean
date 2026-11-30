-- Prove2me | Theorems.hex_4b.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_dual_le_span_89dfc519a1db
-- name    : P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_dual_le_span_89dfc519a1db
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:56.833367+00:00
-- url     : https://prove2.me/theorems/4b7ca475-5c54-5f88-acb3-e2fb96a3b111
-- title:
--   P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt dual le span 89dfc519a1db: P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt dual le span 89dfc519a1db
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt dual le span 89dfc519a1db construction uses the P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt dual le span 89dfc519a1db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeModPrime.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeModPrime.lean#L71-L85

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

theorem P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_dual_le_span_89dfc519a1db (F : HermLattice K i) :
    ∃ u : Fin i → Fin i → K, DualLatticeIndexAlt.dual F.lattice ≤ Submodule.span (𝓞 K) (Set.range u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualLatticeModPrimeAlt».«dual_le_span» := P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_dual_le_span_89dfc519a1db
