-- Prove2me | Theorems.hex_d3.hex_63.Thm_PositivityTheory_Xgf_DPer_conjugate_rt
-- name    : PositivityTheory.Xgf.DPer.conjugate_rt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:46:14.074149+00:00
-- url     : https://prove2.me/theorems/d3637c52-d261-5420-a4e3-49365c730788
-- title:
--   DPer: conjugate rt
-- statement:
--   The DPer construction uses the conjugate rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PrincipalRootReZeroImSq.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PrincipalRootReZeroImSq.lean#L30-L39

import Definitions.hex_64.hex_0c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CoefZeroOfPer
import Definitions.hex_b0.hex_f8.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PrincipalRootReZeroImSq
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

theorem PositivityTheory.Xgf.DPer.conjugate_rt (σ : E →+* ℂ) :
    ComplexEmbedding.conjugate σ (H.rt : E) = H.rt0 ↔ σ (H.rt : E) ≠ H.rt0 := by sorry
