-- Prove2me | Theorems.hex_b7.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExistsAlt_eq_zero_of_dotProduct_gens_ddc7b75991e7
-- name    : P2M_GroundTheory_Heights__Heights_DualLatticeBasisExistsAlt_eq_zero_of_dotProduct_gens_ddc7b75991e7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:58:25.251926+00:00
-- url     : https://prove2.me/theorems/b75e80fc-3864-4d27-b007-4985e94f382b
-- title:
--   P2 M Ground Theory Heights  Heights Dual Lattice Basis Exists Alt eq zero of dot Product gens ddc7b75991e7: P2 M Ground Theory Heights  Heights Dual Lattice Basis Exists Alt eq zero of dot Product gen
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Lattice Basis Exists Alt eq zero of dot Product gens ddc7b75991e7 construction uses the P2 M Ground Theory Heights  Heights Dual Lattice Basis Exists Alt eq zero of dot Product gens ddc7b75991e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeBasisExists.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeBasisExists.lean#L15-L34

import Mathlib
import Definitions.hex_9a.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsLineDegreeDual
import Definitions.hex_d6.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeBasisExists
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
open Matrix NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualLatticeBasisExistsAlt
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_DualLatticeBasisExistsAlt_eq_zero_of_dotProduct_gens_ddc7b75991e7 (F : HermLattice K i) (s : Finset (Fin i → K))
    (hs : Submodule.span (𝓞 K) (s : Set (Fin i → K)) = F.lattice) (φ : Fin i → K)
    (h : ∀ g ∈ s, φ ⬝ᵥ g = 0) : φ = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualLatticeBasisExistsAlt».«eq_zero_of_dotProduct_gens» := P2M_GroundTheory_Heights__Heights_DualLatticeBasisExistsAlt_eq_zero_of_dotProduct_gens_ddc7b75991e7
