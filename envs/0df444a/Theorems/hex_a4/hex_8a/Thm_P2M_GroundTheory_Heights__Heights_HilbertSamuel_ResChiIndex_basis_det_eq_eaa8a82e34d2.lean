-- Prove2me | Theorems.hex_a4.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_basis_det_eq_eaa8a82e34d2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_basis_det_eq_eaa8a82e34d2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:09.863902+00:00
-- url     : https://prove2.me/theorems/a48a9d3b-8807-57ef-ad82-0f55136ea797
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index basis det eq eaa8a82e34d2: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index basis det eq eaa8a82e34d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index basis det eq eaa8a82e34d2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index basis det eq eaa8a82e34d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiIndexLattice.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiIndexLattice.lean#L15-L23

import Mathlib
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
noncomputable section
open Module
variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_basis_det_eq_eaa8a82e34d2 {N : Type*} [AddCommGroup N] [Module ℤ N] {r : ℕ} (b : Basis (Fin r) ℤ N)
    (A : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → N) (hv : ∀ k, v k = ∑ l, A k l • b l) : b.det v = A.det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiIndex».«basis_det_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_basis_det_eq_eaa8a82e34d2
