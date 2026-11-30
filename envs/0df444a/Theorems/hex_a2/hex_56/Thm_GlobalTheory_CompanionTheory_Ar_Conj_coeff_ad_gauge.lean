-- Prove2me | Theorems.hex_a2.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Conj_coeff_ad_gauge
-- name    : GlobalTheory.CompanionTheory.Ar.Conj.coeff_ad_gauge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:35:57.315355+00:00
-- url     : https://prove2.me/theorems/a25654bb-8a6f-43c3-8ee2-6b97b607dd2f
-- title:
--   Conj: coeff ad gauge
-- statement:
--   The Conj construction uses the coeff ad gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/CoeffSyGauge.lean#L25-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/CoeffSyGauge.lean#L25-L57

import Mathlib
import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_BetaInt
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_CoeffSyGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]

theorem GlobalTheory.CompanionTheory.Ar.Conj.coeff_ad_gauge (B : FB R d O) (h : PS k 2 d) (hc : B.IsCanonGauge k h) (a : O) (i j : Fin d) :
    algebraMap R k (coeff (Finsupp.single ((0 : Fin 2), j) 1 + Finsupp.single ((1 : Fin 2), i) 1) (B.ad a)) =
      ((dAct k B (star a)).transpose * sg1 k h - sg1 k h * dAct k B a) i j := by sorry
