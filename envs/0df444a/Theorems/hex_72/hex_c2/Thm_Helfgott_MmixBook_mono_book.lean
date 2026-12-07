-- Prove2me | Theorems.hex_72.hex_c2.Thm_Helfgott_MmixBook_mono_book
-- name    : Helfgott.MmixBook_mono_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:44:11.91753+00:00
-- url     : https://prove2.me/theorems/72c29d35-58a5-5c50-b0a1-ef6b0f3d575c
-- title:
--   Monotonicity of the mixed arc family
-- statement:
--   The mixed family of major arcs used in the repaired Theorem 13.2.1: $M_r = \mathfrak M_{8,r}(x)$ for
--   $r \leq r_0$ and $M_r = \mathfrak M_{8,r}(x/\kappa)$ for $r > r_0$, with $\kappa = 49$. This family is
--   increasing in the level $r$, since the arcs grow with the level and the rescaling $x \mapsto x/\kappa$
--   is absorbed by the parity factor of the major-arc definition.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/Thm1321.lean:136 Mmix_mono

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

/-- The mixed family of major arcs. -/
def MmixBook (x : ℝ) (r₀ n : ℕ) : Set (AddCircle (1:ℝ)) :=
  if n ≤ r₀ then majorArcs 8 n x else majorArcs 8 n (x / κ)

theorem MmixBook_mono_book {x : ℝ} (hx : 0 < x) (r₀ : ℕ) : Monotone (MmixBook x r₀) := by sorry

end Helfgott
