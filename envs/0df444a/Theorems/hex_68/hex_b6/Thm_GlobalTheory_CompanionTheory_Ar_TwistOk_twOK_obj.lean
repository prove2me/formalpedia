-- Prove2me | Theorems.hex_68.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_TwistOk_twOK_obj
-- name    : GlobalTheory.CompanionTheory.Ar.TwistOk.twOK_obj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:46:39.415823+00:00
-- url     : https://prove2.me/theorems/68b65a9b-1a85-55cc-bb64-ca8a4e6f7f56
-- title:
--   Twist Ok: tw OK obj
-- statement:
--   The Twist Ok construction uses the tw OK obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistOkAll.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistOkAll.lean#L10-L11

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_c1.hex_91.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwOk
import Definitions.hex_65.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistOkAll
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwistOk

theorem GlobalTheory.CompanionTheory.Ar.TwistOk.twOK_obj : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B : Type) [CommRing B] (b : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (g : HostAut H) (a : TwIso D g), TwOK o g a := by sorry
