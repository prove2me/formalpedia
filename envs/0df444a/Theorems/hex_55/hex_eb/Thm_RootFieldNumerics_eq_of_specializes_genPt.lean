-- Prove2me | Theorems.hex_55.hex_eb.Thm_RootFieldNumerics_eq_of_specializes_genPt
-- name    : RootFieldNumerics.eq_of_specializes_genPt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:18:03.763529+00:00
-- url     : https://prove2.me/theorems/55eb371d-2636-46b4-ae82-cdb078fb233f
-- title:
--   Root Field Numerics: eq of specializes gen Pt
-- statement:
--   The Root Field Numerics construction uses the eq of specializes gen Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqOfSpecializesGenPt.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqOfSpecializesGenPt.lean#L20-L32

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

theorem RootFieldNumerics.eq_of_specializes_genPt {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    (hb : Function.Bijective (Scheme.stalkClosedPointTo ξ).hom) (x' : X) (h : x' ⤳ genPt ξ) : x' = genPt ξ := by sorry
