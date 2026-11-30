-- Prove2me | Theorems.hex_73.hex_fd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_generic
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU.generic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:28:06.888133+00:00
-- url     : https://prove2.me/theorems/73fd3e91-11f2-59cd-a66b-f54c54275696
-- title:
--   Exp GU: generic
-- statement:
--   The Exp GU construction uses the generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpGUPf.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpGUPf.lean#L63-L78

import Definitions.hex_3c.hex_23.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_UnitIdSt
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_6b.hex_13.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGUPf
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU
open NumberField MvPowerSeries
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FB)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Type} [CommRing S] [Algebra ℚ S] {d n : ℕ} [StarRing (𝓞 E)] (B : FB S d (𝓞 E)) {h : PS S 2 d}
  (hg : B.IsCanonGauge S h)
include hg

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU.generic (w a : 𝓞 E) :
    FB.expS S (-sb ![AQ B.A (1 + a * star a)] (B.hL S h w)) * E2 (B.ad (star a)) (AQ B.A a) (AQ B.A w) =
      E3 B.ph1 (AQ B.A 1) (AQ B.A (a * star a)) (AQ B.A ((1 + a * star a) * w)) *
        E3 B.ph2 (AQ B.A 1) (AQ B.A w) (AQ B.A (a * star a * w)) *
        E3 B.ph2 (AQ B.A (a * star a)) (AQ B.A w) (AQ B.A (a * star a * w)) * E2 (B.ad a) (AQ B.A 1) (AQ B.A (a * w)) *
        FB.expS S (-sb ![AQ B.A a] (B.hL S h w)) ^ 2 * FB.expS S (-sb ![AQ B.A 1] (B.hL S h w)) *
        FB.expS S (-sb ![AQ B.A (a * star a)] (B.hL S h w)) := by sorry
