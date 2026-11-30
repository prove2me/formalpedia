-- Prove2me | Theorems.hex_a2.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_psJet_subst
-- name    : ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_psJet_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:11.318984+00:00
-- url     : https://prove2.me/theorems/a2e849c6-bf57-5e4d-8073-0d7caceff29c
-- title:
--   TL: lim J ps Jet subst
-- statement:
--   The TL construction uses the lim J ps Jet subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L176-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L176-L188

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

theorem ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_psJet_subst {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) (b : Fin 1 × Fin d → PS T n d)
    (hb : ∀ q, constantCoeff (b q) = 0) (φ : Fin d → PS T n d) (hφ : ∀ j, constantCoeff (φ j) = 0)
    (hbφ : ∀ q, b q = φ q.2) (f : PS T 1 d) :
    psJet k (MvPowerSeries.subst b f) = substJ k φ hφ (psJet k f) := by sorry
