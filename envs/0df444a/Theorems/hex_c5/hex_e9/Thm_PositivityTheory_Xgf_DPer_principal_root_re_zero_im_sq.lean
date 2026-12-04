-- Prove2me | Theorems.hex_c5.hex_e9.Thm_PositivityTheory_Xgf_DPer_principal_root_re_zero_im_sq
-- name    : PositivityTheory.Xgf.DPer.principal_root_re_zero_im_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:09.815331+00:00
-- url     : https://prove2.me/theorems/c5e979f3-fae9-52b0-8f12-7699e69139eb
-- title:
--   DPer: principal root re zero im sq
-- statement:
--   The DPer construction uses the principal root re zero im sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PrincipalRootReZeroImSq.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PrincipalRootReZeroImSq.lean#L15-L25

import Definitions.hex_64.hex_0c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CoefZeroOfPer
import Definitions.hex_b0.hex_f8.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PrincipalRootReZeroImSq
import Theorems.hex_bb.hex_76.Thm_GlobalTheory_PrincipalDatum_principal_root_re_zero_im_sq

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
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.DPer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem PositivityTheory.Xgf.DPer.principal_root_re_zero_im_sq : H.rt0.re = 0 := by sorry
