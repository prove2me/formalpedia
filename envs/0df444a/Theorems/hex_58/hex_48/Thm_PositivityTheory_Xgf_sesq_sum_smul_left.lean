-- Prove2me | Theorems.hex_58.hex_48.Thm_PositivityTheory_Xgf_sesq_sum_smul_left
-- name    : PositivityTheory.Xgf.sesq_sum_smul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:16:46.501793+00:00
-- url     : https://prove2.me/theorems/58488ece-1884-5c92-8c8b-6816f47a4865
-- title:
--   Xgf: sesq sum smul left
-- statement:
--   The Xgf construction uses the sesq sum smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DTrans.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DTrans.lean#L19-L25

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_6c.hex_72.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsNsmulMemSpanFullFamily
import Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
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
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)

theorem PositivityTheory.Xgf.sesq_sum_smul_left {I : Type} [Fintype I] (c : I → 𝓞 E) (e : I → D.La) (y : D.La) :
    sesq D (∑ i, c i • e i) y = ∑ i, (c i : E) * sesq D (e i) y := by sorry
