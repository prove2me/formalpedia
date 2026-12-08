-- Prove2me | Theorems.hex_90.hex_b3.Thm_PPSLattice_theorem_4_5_consequent_false
-- name    : PPSLattice.theorem_4_5_consequent_false
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:50:02.557537+00:00
-- url     : https://prove2.me/theorems/90b3f780-1225-57e1-9cc3-41ea4861c65b
-- title:
--   The current blind-garbling interface conflicts with its exact short-key requirement
-- statement:
--   There is no scheme satisfying the current Lean consequent of Theorem 4.5. The contract assigns the same garbled circuit length to all circuits of size at most a public bound, but the sampler interface omits that bound. With the required linear key length, the resulting polynomial output length on a fixed circuit is incompatible with exact correctness for all Boolean truth tables. This statement concerns the mission formalization.
-- source:
--   Prove2Me Lean formalization PPSLattice.theorem_4_5, https://prove2.me/theorems/1894e604-82f8-447b-b200-a19a1f4dfed4. The interface is compared with WW24 Definition 4.1 and Theorem 4.2, https://opencryptology.org/2024/1486/versions/20260428T172000Z.pdf#page=12.

import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
open QAlgorithms.Complexity
set_option autoImplicit false

theorem PPSLattice.theorem_4_5_consequent_false :
    ¬ (∃ G : PPSLattice.Garb, G.Efficient ∧ G.IsBlindGarb ∧ ∀ lam s ell : ℕ,
      1 ≤ lam → 1 ≤ s → 1 ≤ ell → ∀ gk ∈ (G.setup lam s ell).support,
      gk.length = ell * (2 * lam + 1) ∧ ∀ x : Str, x.length = ell →
        (G.inpGarb gk x).length = ell * (lam + 1)) := by sorry
