-- Prove2me | Theorems.hex_87.hex_64.Thm_GlobalTheory_Poinc_ModelAt_mem_of_isIntegralElem
-- name    : GlobalTheory.Poinc.ModelAt.mem_of_isIntegralElem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:53:05.449489+00:00
-- url     : https://prove2.me/theorems/876477cd-0574-5e9f-ad2e-324c1bab36ca
-- title:
--   Model At: mem of is Integral Elem
-- statement:
--   The Model At construction uses the mem of is Integral Elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteChartMapToNormalFiniteModel.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteChartMapToNormalFiniteModel.lean#L23-L32

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_1c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteChartMapToNormalFiniteModel
import Theorems.hex_8e.hex_8e.Thm_GlobalTheory_Ex_mem_of_isIntegralElem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.ModelAt
open GlobalTheory.Points GlobalTheory.ZH.RatModel

theorem GlobalTheory.Poinc.ModelAt.mem_of_isIntegralElem {o Ω A : Type} [CommRing o] [Field Ω] [Algebra o Ω] [CommRing A]
    (S : Subalgebra o Ω) [IsFractionRing S Ω] [IsIntegrallyClosed S] (σ : A →+* Ω) (hσ : ∀ a, σ a ∈ S) {x : Ω}
    (hx : σ.IsIntegralElem x) : x ∈ S := by sorry
