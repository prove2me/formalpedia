-- Prove2me | Theorems.hex_a1.hex_51.Thm_UpperTheory_V_X_lx_core
-- name    : UpperTheory.V.X.lx_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:03.676155+00:00
-- url     : https://prove2.me/theorems/a151e27d-9cc1-460c-9dcc-3061c8bdf674
-- title:
--   X: lx core
-- statement:
--   The X construction uses the lx core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/LxCore.lean#L65-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/LxCore.lean#L65-L220

import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_ExistsPowDvdSubOfTwoPowDvdSubOne
import Definitions.hex_13.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_TwoPowDvdSubOneOrAddOneOfPowTwoPow
import Definitions.hex_ad.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SumFilterTwoPowRootsEqZeroOfSumEqZero
import Definitions.hex_62.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_LxCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.X

theorem UpperTheory.V.X.lx_core {k : Type} [Field k] (l : ℕ) [Fact l.Prime] [CharP k l] (hl : l ≠ 2) (d e m s : ℕ) (a : ℤ) (he : 2 ≤ e) (ha : Odd a)
    (hQ : ((l ^ d : ℕ) : ℤ) = 1 + 2 ^ e * a) (hm : e ≤ m) (hs : s ≤ 2 ^ m) (hs1 : 1 < s) (hse : 2 ^ e ∣ s)
    (ξ : ZMod (2 ^ (m + e)) →* k) (hz : ∀ u, ¬ IsUnit u → ξ u = 0) (hh : ξ (1 + 2 ^ (m + e - 1)) = -1)
    (g : ZMod (2 ^ (m + e)) → k) (hg : ∀ u, g u ^ (l ^ d) = g u) (φ : ℕ → k) (c : k)
    (hd : ∀ u, g u - g (u - s) = c - if u.val < s then φ u.val else 0) (h1 : φ 1 = 1) (hodd : φ (s - 1) * ξ (-1) = -1) :
    ∑ u, ξ u * g u ≠ 0 := by sorry
