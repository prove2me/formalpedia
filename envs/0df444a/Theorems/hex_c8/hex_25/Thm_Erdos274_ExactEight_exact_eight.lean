-- Prove2me | Theorems.hex_c8.hex_25.Thm_Erdos274_ExactEight_exact_eight
-- name    : Erdos274.ExactEight.exact_eight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:34.271825+00:00
-- url     : https://prove2.me/theorems/c8254eca-1608-508b-86c6-001885c3036e
-- title:
--   Exact Eight: exact eight
-- statement:
--   **The exact-8 chamber** at `p = 7`: `2^{ord₇ 2} = 7 + 1`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExactEight.lean#L208-L215
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExactEight.lean#L208-L215

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExactEight
open MulAction QuotientShadow SevenJoin Chamber CyclotomicBlock
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)

theorem Erdos274.ExactEight.exact_eight (hres : IsPResidual 7 F) {j k : κ} {δ : G ⧸ F}
    (hj : loc C F j = 2 ^ orderOf (2 : ZMod 7))
    (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) :
    7 ∣ loc C F k ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F k := by sorry
