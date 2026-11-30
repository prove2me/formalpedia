-- Prove2me | Theorems.hex_54.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_HodgeCptTest_rootLat_gen
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeCptTest.rootLat_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:48:31.493595+00:00
-- url     : https://prove2.me/theorems/54c35076-ac28-4511-9884-2e99a27832bc
-- title:
--   Hodge Cpt Test: root Lat gen
-- statement:
--   The Hodge Cpt Test construction uses the root Lat gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ImaginaryRootConj.lean#L119-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ImaginaryRootConj.lean#L119-L146

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeCptTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)

theorem GlobalTheory.CompanionTheory.Ar.HodgeCptTest.rootLat_gen {𝔐 : HodgeCpt Y S y} (Fl : 𝔐.Flag) (r) (q : Cpt 𝔐.ξ) (t : Ω)
    (ht : ((𝔐.V (HodgeCpt.rootIdx D r).1).gr (Fl.b (HodgeCpt.rootIdx D r).1) (HodgeCpt.rootIdx D r).2).IsGenAt q t) :
    (Fl.rootLat r).IsGenAt q (t ^ HodgeCpt.rootSgn D r) := by sorry
