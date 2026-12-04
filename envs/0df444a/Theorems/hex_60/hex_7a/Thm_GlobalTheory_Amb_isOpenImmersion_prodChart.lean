-- Prove2me | Theorems.hex_60.hex_7a.Thm_GlobalTheory_Amb_isOpenImmersion_prodChart
-- name    : GlobalTheory.Amb.isOpenImmersion_prodChart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:57:30.249323+00:00
-- url     : https://prove2.me/theorems/607aec17-93b5-5c72-99b8-7800f99e2bd6
-- title:
--   Amb: is Open Immersion prod Chart
-- statement:
--   The Amb construction uses the is Open Immersion prod Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyPb.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyPb.lean#L45-L55

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]
variable {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) {σ τ : Type}
variable {f g} {e : Sp (MvPolynomial σ k) ⟶ X} {e' : Sp (MvPolynomial τ k) ⟶ Y}
  {he : e ≫ f = spMap (MvPolynomial.C : k →+* MvPolynomial σ k)}
  {he' : e' ≫ g = spMap (MvPolynomial.C : k →+* MvPolynomial τ k)}

theorem GlobalTheory.Amb.isOpenImmersion_prodChart [IsOpenImmersion e] [IsOpenImmersion e'] :
    IsOpenImmersion (prodChart f g e e' he he') := by sorry
