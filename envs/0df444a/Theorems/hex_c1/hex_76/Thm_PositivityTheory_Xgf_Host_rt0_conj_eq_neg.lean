-- Prove2me | Theorems.hex_c1.hex_76.Thm_PositivityTheory_Xgf_Host_rt0_conj_eq_neg
-- name    : PositivityTheory.Xgf.Host_rt0_conj_eq_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:21:59.017579+00:00
-- url     : https://prove2.me/theorems/c1764b22-ec0f-5fbe-9f88-92d5f3301b73
-- title:
--   Xgf: Host rt0 conj eq neg
-- statement:
--   The Xgf construction uses the Host rt0 conj eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GPartBasis.lean#L170-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GPartBasis.lean#L170-L188

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_ac.hex_5e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GPartBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf
open Module Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Xgf.Host_rt0_conj_eq_neg (H : Host E) : starRingEnd ℂ H.rt0 = -H.rt0 := by sorry
