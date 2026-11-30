-- Prove2me | Theorems.hex_c0.hex_03.Thm_CoverDenseAlt_spMap_spMap
-- name    : CoverDenseAlt.spMap_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:25:23.205256+00:00
-- url     : https://prove2.me/theorems/c0039e1c-db3f-41df-b6e2-60e6757a0252
-- title:
--   Cover Dense Alt: sp Map sp Map
-- statement:
--   The Cover Dense Alt construction uses the sp Map sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L65-L67

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CoverDenseAlt
variable {Z : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']

theorem CoverDenseAlt.spMap_spMap {A'' : Type} [CommRing A''] (φ : A →+* A') (ψ : A' →+* A'') :
    spMap ψ ≫ spMap φ = spMap (ψ.comp φ) := by sorry
