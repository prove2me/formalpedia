-- Prove2me | Theorems.hex_b1.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_coverAlg
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.coverAlg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:12.10105+00:00
-- url     : https://prove2.me/theorems/b18dae5b-4520-4b8e-84a9-d1a3d65bd8c0
-- title:
--   Tor: cover Alg
-- statement:
--   The Tor construction uses the cover Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/QkExtExistsSt.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/QkExtExistsSt.lean#L26-L47

import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped Pointwise

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.coverAlg {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Level H) (N : Type)
    [AddCommGroup N] [Module (𝓞 E) N] (a : N)
    (ha : ∀ m ∈ l.Mb, m • a ∈ ((l.M : 𝓞 E)) • (⊤ : Submodule (𝓞 E) N)) :
    a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) N) := by sorry
