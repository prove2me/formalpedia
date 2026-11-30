-- Prove2me | Theorems.hex_a3.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_substJ_mk
-- name    : ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_substJ_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:13.759367+00:00
-- url     : https://prove2.me/theorems/a3890e2b-fefe-59ec-97bc-18558959d943
-- title:
--   TL: lim J subst J mk
-- statement:
--   The TL construction uses the lim J subst J mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L171-L174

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

theorem ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_substJ_mk {n d : ℕ} (m : ℕ) (φ : Fin d → PS T n d) (hφ : ∀ j, constantCoeff (φ j) = 0)
    (P : MvPolynomial (Fin 1 × Fin d) T) :
    substJ m φ hφ (Ideal.Quotient.mk _ P) = MvPolynomial.aeval (fun q => psJet m (φ q.2)) P := by sorry
