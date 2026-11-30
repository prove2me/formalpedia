-- Prove2me | Theorems.hex_7d.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_HodgeCptTest_rootIdx_bijective
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeCptTest.rootIdx_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:48:42.106714+00:00
-- url     : https://prove2.me/theorems/7de8d513-d6f6-457f-854a-d656a83a2c1b
-- title:
--   Hodge Cpt Test: root Idx bijective
-- statement:
--   The Hodge Cpt Test construction uses the root Idx bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ImaginaryRootConj.lean#L36-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ImaginaryRootConj.lean#L36-L64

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

theorem GlobalTheory.CompanionTheory.Ar.HodgeCptTest.rootIdx_bijective (D : Datum H) : Function.Bijective (HodgeCpt.rootIdx D) := by sorry
