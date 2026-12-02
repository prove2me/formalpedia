-- Prove2me | Theorems.hex_9a.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_tw_iso_nonempty
-- name    : GlobalTheory.CompanionTheory.Ar.tw_iso_nonempty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:00:51.557452+00:00
-- url     : https://prove2.me/theorems/9a0af46e-6dc4-5b51-95ea-403d9ba88f86
-- title:
--   Ar: tw iso nonempty
-- statement:
--   The Ar construction uses the tw iso nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistIsoNonempty.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistIsoNonempty.lean#L10-L11

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_f0.hex_41.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_Imports
import Definitions.hex_84.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistIsoNonempty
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.tw_iso_nonempty : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : HostAut H), Nonempty (TwIso D g) := by sorry
