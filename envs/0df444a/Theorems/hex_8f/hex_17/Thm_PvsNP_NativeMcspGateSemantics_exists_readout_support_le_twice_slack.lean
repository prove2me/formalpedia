-- Prove2me | Theorems.hex_8f.hex_17.Thm_PvsNP_NativeMcspGateSemantics_exists_readout_support_le_twice_slack
-- name    : PvsNP.NativeMcspGateSemantics.exists_readout_support_le_twice_slack
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T09:31:24.257064+00:00
-- url     : https://prove2.me/theorems/8f179d2e-6d70-4b8d-9ffd-75bacf9dceaa
-- title:
--   Near-saturated native circuits bound the shared selector support of label schedules
-- statement:
--   Let a family of Boolean truth tables be indexed by arbitrary Boolean label assignments. Each table has a native circuit of size at most s and a cofactor requiring at least q gates, with q at least two. On a prescribed set of payload sites, suppose each selector assignment specifies which label supplies the bit for every member of the family. Then one common set of at most twice s minus q selector coordinates determines the full schedule of labels.
-- source:
--   Near-saturation and diagnostic label selection in PvsNPMcspPermutationVisibility.lean.

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

theorem PvsNP.NativeMcspGateSemantics.exists_readout_support_le_twice_slack {n k m s q : ℕ} {Label Site : Type}
    [Fintype Label] [DecidableEq Label] (positive : 2 ≤ q)
    (split : Fin n ≃ Fin k ⊕ Fin m) (family : (Label → Bool) → Table n)
    (fit : ∀ x, gateBound (family x) s)
    (hard : ∀ x, ∃ pin, ¬ gateBound (cofactor split pin (family x)) (q-1))
    (location : Site → (Fin m → Bool)) (readout : (Fin k → Bool) → Site → Label)
    (labels : ∀ x a u, cofactor split a (family x) (location u) = x (readout a u)) :
    ∃ support : Finset (Fin k), support.card ≤ 2*(s-q) ∧
      ∀ a b : Fin k → Bool, (∀ i ∈ support, a i = b i) → readout a = readout b := by sorry
