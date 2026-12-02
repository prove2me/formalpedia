-- Prove2me | Theorems.hex_bd.hex_87.Thm_LateralTheory_E_LocTensorPf_isLocalRing_of_maximal_over_and_power_in_range
-- name    : LateralTheory.E.LocTensorPf.isLocalRing_of_maximal_over_and_power_in_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:13.318602+00:00
-- url     : https://prove2.me/theorems/bd87c61b-8a66-513f-b1ac-56b3fdefad3e
-- title:
--   Loc Tensor Pf: is Local Ring of maximal over and power in range
-- statement:
--   The Loc Tensor Pf construction uses the is Local Ring of maximal over and power in range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L8-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L8-L43

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf

theorem LateralTheory.E.LocTensorPf.isLocalRing_of_maximal_over_and_power_in_range (Z X B : Type) [CommRing Z] [CommRing X] [CommRing B] [IsLocalRing X] [IsLocalRing B] [Nontrivial Z]
    (u : X →+* Z) (v : B →+* Z)
    (hM : ∀ M : Ideal Z, M.IsMaximal → IsLocalRing.maximalIdeal X ≤ M.comap u ∧ IsLocalRing.maximalIdeal B ≤ M.comap v)
    (hF : ∀ z : Z, ∃ N : ℕ, 0 < N ∧ ∃ y : X,
      z ^ N - u y ∈ Ideal.map u (IsLocalRing.maximalIdeal X) ⊔ Ideal.map v (IsLocalRing.maximalIdeal B)) :
    IsLocalRing Z := by sorry
