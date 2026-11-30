-- Prove2me | Theorems.hex_92.hex_06.Thm_RamanujanNested_rollUp_classicalCoeff_le_of_tail_le
-- name    : RamanujanNested.rollUp_classicalCoeff_le_of_tail_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:31.482623+00:00
-- url     : https://prove2.me/theorems/9206523c-c78c-42a1-8876-45e126b0d350
-- title:
--   Ramanujan Nested: roll Up classical Coeff le of tail le
-- statement:
--   **Table 3, "tail-independence", made rigorous.** Any tail policy
--   `T(d) ≤ N+d` gives a truncated radical bounded by `N` — combining
--   `rollUp_mono_seed` (monotonicity in the seed, `Monotone.lean`) with the exact
--   rolling identity above. This is exactly the informal reasoning of Appendix
--   A.1's Table 3 ("since the map `T ↦ R_1^{(d)}(T)` is monotone increasing and
--   `T=N+d` yields `R_1^{(d)}=N` exactly, any policy satisfying `T(d) ≤ N+d` is
--   guaranteed to approach `N` from below without ever exceeding it"), made
--   precise: the five concrete tail policies in the table (`T=0`, `T=1`,
--   `T=d/2`, `T=√d`, `T=d`) are all instances with `T(d) ≤ N+d` at `N=3`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L167-L175
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L167-L175

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_classicalCoeff_le_of_tail_le {N T : ℝ} (hN : 2 ≤ N) (d : ℕ)
    (hT : T ≤ N + (d : ℝ)) :
    rollUp (classicalCoeff N) T d ≤ N := by sorry
