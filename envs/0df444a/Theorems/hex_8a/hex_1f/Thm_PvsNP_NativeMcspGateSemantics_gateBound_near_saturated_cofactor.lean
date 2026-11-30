-- Prove2me | Theorems.hex_8a.hex_1f.Thm_PvsNP_NativeMcspGateSemantics_gateBound_near_saturated_cofactor
-- name    : PvsNP.NativeMcspGateSemantics.gateBound_near_saturated_cofactor
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T08:54:59.829114+00:00
-- url     : https://prove2.me/theorems/8a1fcf9c-19c5-448a-9caa-c4c53fc9b884
-- title:
--   Near-saturated native circuit cofactors limit selector dependence
-- statement:
--   Suppose a Boolean function admits a native gate list of length at most s. Fix any k input coordinates. If the resulting cofactor needs at least q gates, where q is at least two, then there is a set of at most s minus q fixed coordinates such that the original function is determined by these coordinates together with all the unfixed coordinates.
-- source:
--   Backward register demands for the native gate-list compiler in PvsNPMcspCofactorSaturation.lean.

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

theorem PvsNP.NativeMcspGateSemantics.gateBound_near_saturated_cofactor {n k m s q : ℕ} (positive : 2 ≤ q)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (small : gateBound f s) (tight : ¬ gateBound (cofactor split pin f) (q-1)) :
    ∃ needed : Finset (Fin k), needed.card ≤ s-q ∧
      ∀ a b : Fin n → Bool,
        (∀ j : Fin m, a (split.symm (.inr j)) = b (split.symm (.inr j))) →
        (∀ i ∈ needed, a (split.symm (.inl i)) = b (split.symm (.inl i))) →
        f a = f b := by sorry
