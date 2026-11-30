-- Prove2me | Theorems.hex_56.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_add
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsCub.N_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:44:53.015732+00:00
-- url     : https://prove2.me/theorems/56c9657f-be34-4e77-9183-1da9bd7e747c
-- title:
--   Is Cub: N add
-- statement:
--   The Is Cub construction uses the N add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubeVal.lean#L61-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubeVal.lean#L61-L78

import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
variable {A U : Type} [CommGroup A] [CommGroup U]
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsCub
variable {θ : A → A → A → U} (h : IsCub θ)
include h

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsCub.N_add (k : ℕ) (a m x b : A) :
    cubN θ k a m (x * b) * θ a x b * θ m x b ^ k = θ (a * m ^ k) x b * cubN θ k a m x * cubN θ k a m b := by sorry
