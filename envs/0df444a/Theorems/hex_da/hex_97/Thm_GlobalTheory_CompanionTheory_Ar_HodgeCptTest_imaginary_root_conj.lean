-- Prove2me | Theorems.hex_da.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_HodgeCptTest_imaginary_root_conj
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeCptTest.imaginary_root_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:57:00.244413+00:00
-- url     : https://prove2.me/theorems/da97eadf-aa59-4629-8d2f-f9fd6738cea5
-- title:
--   Hodge Cpt Test: imaginary root conj
-- statement:
--   The Hodge Cpt Test construction uses the imaginary root conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ImaginaryRootConj.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ImaginaryRootConj.lean#L15-L30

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

theorem GlobalTheory.CompanionTheory.Ar.HodgeCptTest.imaginary_root_conj (H : Host E) : starRingEnd ℂ H.rt0 = -H.rt0 := by sorry
