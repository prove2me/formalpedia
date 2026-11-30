-- Prove2me | Theorems.hex_88.hex_a5.Thm_RootFieldNumerics_spMap_genMap
-- name    : RootFieldNumerics.spMap_genMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:11:52.679992+00:00
-- url     : https://prove2.me/theorems/88a5e095-1b7f-5b95-8ed3-78f9db60efe3
-- title:
--   Root Field Numerics: sp Map gen Map
-- statement:
--   The Root Field Numerics construction uses the sp Map gen Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqOfSpecializesGenPt.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqOfSpecializesGenPt.lean#L12-L18

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_ac.hex_05.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqOfSpecializesGenPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open RootFieldNumerics
variable {X : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem RootFieldNumerics.spMap_genMap (ξ : Spec (CommRingCat.of Ω) ⟶ X) (p : Cpt ξ) :
    Spec.map (CommRingCat.ofHom (genMap ξ p)) ≫ X.fromSpecStalk p.1 = ξ := by sorry
