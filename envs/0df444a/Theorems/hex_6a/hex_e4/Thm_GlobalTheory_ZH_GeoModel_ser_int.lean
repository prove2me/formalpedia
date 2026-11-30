-- Prove2me | Theorems.hex_6a.hex_e4.Thm_GlobalTheory_ZH_GeoModel_ser_int
-- name    : GlobalTheory.ZH.GeoModel.ser_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:13:34.020227+00:00
-- url     : https://prove2.me/theorems/6ae44e43-da5e-503e-828e-7349592485a3
-- title:
--   Geo Model: ser int
-- statement:
--   The Geo Model construction uses the ser int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsLevelPoint.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsLevelPoint.lean#L106-L110

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GeoModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.UT
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p}

theorem GlobalTheory.ZH.GeoModel.ser_int (t : ρ.GeoTest p y₀) (a : t.u.PtC) (w : S.J → PadicAlgCl p)
    (hw : Crd (t.u.H S.N) t.σ (t.u.toG a) w) :
    ∃ ν : t.u.D.toPre.X →+ ℝ, Ser t.l.q S.N t.cls w ν ∧
      ((∃ m, ∀ α, ν α = QuadraticMap.polar t.l.q m α) → t.u.Int a) := by sorry
