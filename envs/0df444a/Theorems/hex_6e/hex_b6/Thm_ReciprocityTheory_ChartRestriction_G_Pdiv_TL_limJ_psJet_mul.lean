-- Prove2me | Theorems.hex_6e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_psJet_mul
-- name    : ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_psJet_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:09.365133+00:00
-- url     : https://prove2.me/theorems/6eb6d2f3-10bf-5d09-8f06-d726e5d99de4
-- title:
--   TL: lim J ps Jet mul
-- statement:
--   The TL construction uses the lim J ps Jet mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L190-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L190-L192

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
variable {T : Type} [CommRing T]

theorem ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_psJet_mul {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) (f g : PS T n d) :
    psJet k (f * g) = psJet k f * psJet k g := by sorry
