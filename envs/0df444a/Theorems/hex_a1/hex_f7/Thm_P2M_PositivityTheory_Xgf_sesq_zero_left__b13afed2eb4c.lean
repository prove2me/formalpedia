-- Prove2me | Theorems.hex_a1.hex_f7.Thm_P2M_PositivityTheory_Xgf_sesq_zero_left__b13afed2eb4c
-- name    : P2M_PositivityTheory_Xgf_sesq_zero_left__b13afed2eb4c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:41.277253+00:00
-- url     : https://prove2.me/theorems/a1f7416f-6f5f-5e03-82ed-e84498abf313
-- title:
--   P2 M Positivity Theory Xgf sesq zero left  b13afed2eb4c: P2 M Positivity Theory Xgf sesq zero left  b13afed2eb4c
-- statement:
--   The P2 M Positivity Theory Xgf sesq zero left  b13afed2eb4c construction uses the P2 M Positivity Theory Xgf sesq zero left  b13afed2eb4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DTrans.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DTrans.lean#L14-L17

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

theorem P2M_PositivityTheory_Xgf_sesq_zero_left__b13afed2eb4c (y : D.La) : sesq D 0 y = 0 := by sorry

alias «PositivityTheory».«Xgf».«sesq_zero_left'» := P2M_PositivityTheory_Xgf_sesq_zero_left__b13afed2eb4c
