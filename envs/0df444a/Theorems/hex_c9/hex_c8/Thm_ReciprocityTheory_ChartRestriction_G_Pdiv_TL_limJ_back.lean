-- Prove2me | Theorems.hex_c9.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_back
-- name    : ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_back
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:10:48.822427+00:00
-- url     : https://prove2.me/theorems/c9c86289-9ead-55d8-a379-e7b1849be51d
-- title:
--   TL: lim J back
-- statement:
--   The TL construction uses the lim J back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L226-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L226-L242

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
variable {O : Type} [CommRing O] (p : ℕ) [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_back (x : ∀ n, O ⧸ Ideal.span {(p : O) ^ (n + 1)})
    (hx : ∀ n, redQ p n (x (n + 1)) = x n) (m : ℕ) :
    ∀ j (a : O), Ideal.Quotient.mk (Ideal.span {(p : O) ^ (m + j + 1)}) a = x (m + j) →
      Ideal.Quotient.mk (Ideal.span {(p : O) ^ (m + 1)}) a = x m := by sorry
