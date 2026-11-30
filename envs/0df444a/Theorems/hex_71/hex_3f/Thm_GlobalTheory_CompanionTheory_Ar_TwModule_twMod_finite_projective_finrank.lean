-- Prove2me | Theorems.hex_71.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_twMod_finite_projective_finrank
-- name    : GlobalTheory.CompanionTheory.Ar.TwModule.twMod_finite_projective_finrank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:11.580729+00:00
-- url     : https://prove2.me/theorems/713f9e62-5b30-5361-9128-c103d1432b47
-- title:
--   Tw Module: tw Mod finite projective finrank
-- statement:
--   The Tw Module construction uses the tw Mod finite projective finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistedModuleFiniteProjectiveRank.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistedModuleFiniteProjectiveRank.lean#L78-L84

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.TwModule.twMod_finite_projective_finrank :
    ∀ (O : Type) [CommRing O] [IsDomain O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]
      [Module.Finite O L] [Module.Projective O L],
      Module.Finite O (TwMod s L) ∧ Module.Projective O (TwMod s L) ∧
        Module.finrank O (TwMod s L) = Module.finrank O L := by sorry
