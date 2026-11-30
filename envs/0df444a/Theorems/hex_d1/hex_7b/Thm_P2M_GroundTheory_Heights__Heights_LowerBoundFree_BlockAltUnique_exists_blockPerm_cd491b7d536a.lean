-- Prove2me | Theorems.hex_d1.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_exists_blockPerm_cd491b7d536a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_exists_blockPerm_cd491b7d536a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:02:05.734842+00:00
-- url     : https://prove2.me/theorems/d17bdd35-0de3-5f7f-8cf0-2f338b1a7b3c
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique exists block Perm cd491b7d536a: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique exists block Perm cd491b7d53
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique exists block Perm cd491b7d536a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique exists block Perm cd491b7d536a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L176-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L176-L204

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_exists_blockPerm_cd491b7d536a (hj : j ≤ N) (b : Ψ × Fin N →₀ ℕ)
    (hinj : ∀ τ (i k : Fin N), ((i : ℕ) < j ↔ (k : ℕ) < j) → b (τ, i) = b (τ, k) → i = k)
    (hdeg : b.degree = (rhoBlock Ψ N j).degree) :
    ∃ w, IsBlockPerm Ψ N j w ∧ Finsupp.mapDomain (weylAct Ψ N w) b = rhoBlock Ψ N j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«exists_blockPerm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_exists_blockPerm_cd491b7d536a
