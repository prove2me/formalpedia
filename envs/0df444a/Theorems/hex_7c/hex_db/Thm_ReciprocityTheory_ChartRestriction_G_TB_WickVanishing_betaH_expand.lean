-- Prove2me | Theorems.hex_7c.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_betaH_expand
-- name    : ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.betaH_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:58:17.095522+00:00
-- url     : https://prove2.me/theorems/7cdb01d2-b9d1-5e79-9d8e-0f1510f15867
-- title:
--   Wick Vanishing: beta H expand
-- statement:
--   The Wick Vanishing construction uses the beta H expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/WickVanishing/BetaInt.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/WickVanishing/BetaInt.lean#L11-L25

import Definitions.hex_e5.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeBilinearTermEqNegDoubleSum
import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_BetaInt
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Finsupp
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing

theorem ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.betaH_expand {k : Type} [CommRing k] {d : ℕ} (s : Matrix (Fin d) (Fin d) k) (u φ u' φ' : Fin d → k) :
    betaH k (u, fun i => φ i - s.mulVec u i) (u', fun i => φ' i - s.mulVec u' i) =
      ∑ i, (φ' i * u i - φ i * u' i) + ∑ i, ∑ j, (s j i - s i j) * u i * u' j := by sorry
