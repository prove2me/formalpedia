-- Prove2me | Theorems.hex_7b.hex_89.Thm_GlobalTheory_UChart_SepBModel_mem_of_fromBase
-- name    : GlobalTheory.UChart.SepBModel.mem_of_fromBase
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:08:53.912691+00:00
-- url     : https://prove2.me/theorems/7b89cc41-e76c-5c52-a6a4-8dcb3684a45c
-- title:
--   Sep BModel: mem of from Base
-- statement:
--   The Sep BModel construction uses the mem of from Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorusMemOfSepAtBTate.lean#L212-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorusMemOfSepAtBTate.lean#L212-L239

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UChart GlobalTheory.UChart.SepBModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
open InhTate

theorem GlobalTheory.UChart.SepBModel.mem_of_fromBase {W : Type} [CommRing W] (ιb : W →+* InhTate.R) (u : ℤ → ℤ → InhTate.Rˣ)
    (h : FromBase tatePre (tGens u) ιb) {K : Type} [Field K] (ev : InhTate.R →+* K) (k₀ : Subfield K)
    (hk : ∀ a, ev (ιb a) ∈ k₀) (a b : ℤ) : ev (u a b) ∈ k₀ := by sorry
