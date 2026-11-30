-- Prove2me | Theorems.hex_69.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_LatticeModel_mem_dual_8941773f3eb5
-- name    : P2M_GroundTheory_Heights__Heights_LatticeModel_mem_dual_8941773f3eb5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T03:29:02.892988+00:00
-- url     : https://prove2.me/theorems/699a2eb0-183a-4d14-a345-2865f6385c3a
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Model mem dual 8941773f3eb5: P2 M Ground Theory Heights  Heights Lattice Model mem dual 8941773f3eb5
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Model mem dual 8941773f3eb5 construction uses the P2 M Ground Theory Heights  Heights Lattice Model mem dual 8941773f3eb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/POneBlockModelA.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/POneBlockModelA.lean#L53-L54

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_5b.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockModelA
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
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.LatticeModel
variable {K : Type} [Field K] [NumberField K]
variable {m N : ℕ} {L : Submodule (𝓞 K) (Fin m → K)} {φ : Fin (N + 1) → Fin m → K}

theorem P2M_GroundTheory_Heights__Heights_LatticeModel_mem_dual_8941773f3eb5 (hφ : IsDualBasis L φ) (b : Fin (N + 1)) : φ b ∈ latticeDual L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeModel».«mem_dual» := P2M_GroundTheory_Heights__Heights_LatticeModel_mem_dual_8941773f3eb5
