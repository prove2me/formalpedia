-- Prove2me | Theorems.hex_5e.hex_e1.Thm_PositivityTheory_Xgf_OntoKer_P_smul
-- name    : PositivityTheory.Xgf.OntoKer.P_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:24:31.41951+00:00
-- url     : https://prove2.me/theorems/5ee105eb-3180-5271-a1c7-f86d52686eed
-- title:
--   Onto Ker: P smul
-- statement:
--   The Onto Ker construction uses the P smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoA.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoA.lean#L47-L55

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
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
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {P : D.La →+ (Fin g → ℂ)}

theorem PositivityTheory.Xgf.OntoKer.P_smul (hP : IsPeriod D ty P) {b : Bool} (a : PureType.lat hP (sgnRt H b)) (α : OK H) :
    P ((α : 𝓞 E) • (a : D.La)) = kap ty H b α • P a := by sorry
