-- Prove2me | Theorems.hex_a4.hex_dd.Thm_GlobalTheory_HSCore_IntLift_mulPow_mem_global
-- name    : GlobalTheory.HSCore.IntLift.mulPow_mem_global
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:52:50.214434+00:00
-- url     : https://prove2.me/theorems/a4ddca6c-5a6d-560b-b8d3-2426e3e586e7
-- title:
--   Int Lift: mul Pow mem global
-- statement:
--   The Int Lift construction uses the mul Pow mem global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralLiftSymbol.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralLiftSymbol.lean#L18-L24

import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Mathlib
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
import Definitions.hex_d8.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLiftSymbol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSCore GlobalTheory.HSCore.IntLift
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.HSCore.IntLift.mulPow_mem_global (G : Geo K) (s : Fin G.D → Fin G.N → K) {a j l : ℕ} (h : j + a = l)
    (α : MonoDeg (Fin G.D) a) {m : G.Sec j} (hm : m ∈ G.global j) : mulPow G s h α m ∈ G.global l := by sorry
