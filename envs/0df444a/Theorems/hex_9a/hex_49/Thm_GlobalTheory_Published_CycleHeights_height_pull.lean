-- Prove2me | Theorems.hex_9a.hex_49.Thm_GlobalTheory_Published_CycleHeights_height_pull
-- name    : GlobalTheory.Published.CycleHeights.height_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:01:10.31373+00:00
-- url     : https://prove2.me/theorems/9a49e3c8-db8d-5702-89aa-1fd8c4abaca2
-- title:
--   Cycle Heights: height pull
-- statement:
--   The Cycle Heights construction uses the height pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ResidueDegreeOfIsClosedImmersion.lean#L164-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ResidueDegreeOfIsClosedImmersion.lean#L164-L178

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GenericOfIsIsoRestrict_b1b2d6bc2924fe46
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.CycleHeights
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {D e : ℕ}

theorem GlobalTheory.Published.CycleHeights.height_pull (H : CycleHeights) (hX : IsArithVar p D) (hY : IsArithVar q e) (π : Y ⟶ X) (hπ : π ≫ p = q)
    {L : HermLB p} {h : X → ℝ} {h' : Y → ℝ} (hh : L.IsArithHeight h) (hh' : (L.pull π hπ).IsArithHeight h')
    {W : Scheme.{0}} [IsIntegral W] (j : W ⟶ Y) [IsClosedImmersion j] (hc : CharZero Γ(W, ⊤)) {d : ℕ}
    (hd : topologicalKrullDim W = (d + 1 : ℕ))
    (hd' : topologicalKrullDim (closure ({π (j (genericPoint W))} : Set X)) = (d + 1 : ℕ))
    (hm : π.residueDegree (j (genericPoint W)) ≠ 0) :
    h' (j (genericPoint W)) = π.residueDegree (j (genericPoint W)) * h (π (j (genericPoint W))) := by sorry
