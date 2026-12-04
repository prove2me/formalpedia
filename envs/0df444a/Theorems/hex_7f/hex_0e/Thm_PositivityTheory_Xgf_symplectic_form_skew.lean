-- Prove2me | Theorems.hex_7f.hex_0e.Thm_PositivityTheory_Xgf_symplectic_form_skew
-- name    : PositivityTheory.Xgf.symplectic_form_skew
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:15.06245+00:00
-- url     : https://prove2.me/theorems/7f0ef29f-5b95-5454-a7b7-08435de1e003
-- title:
--   Xgf: symplectic form skew
-- statement:
--   The Xgf construction uses the symplectic form skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PureTypeLatticesOrthogonal.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PureTypeLatticesOrthogonal.lean#L12-L15

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Definitions.hex_2d.hex_95.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PureTypeLatticesOrthogonal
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem PositivityTheory.Xgf.symplectic_form_skew (D : Datum H) (x y : D.La) : D.EF x y = -D.EF y x := by sorry
