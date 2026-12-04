-- Prove2me | Theorems.hex_db.hex_27.Thm_GlobalTheory_TwistTop_refines_foldr
-- name    : GlobalTheory.TwistTop.refines_foldr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:04:24.973512+00:00
-- url     : https://prove2.me/theorems/db27ef88-96f7-5a20-a595-ac8b21649439
-- title:
--   Twist Top: refines foldr
-- statement:
--   The Twist Top construction uses the refines foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderEqGenericPoint.lean#L208-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderEqGenericPoint.lean#L208-L224

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ChartGlue GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TwistTop
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k}
variable {N L T T' : HermLB p} {π : N.B.ι → L.B.ι} {s s' : (k →+* ℂ) → ℝ}

theorem GlobalTheory.TwistTop.refines_foldr {κ : Type} (M : κ → HermLB p) (c : κ → (k →+* ℂ) → ℝ) (i₀ : κ)
    (h₀ : ∃ π, Refines (M i₀) L π (c i₀)) (h : ∀ i, i ≠ i₀ → Const (M i) (c i)) (l : List κ) (hl : l.Nodup) :
    (i₀ ∉ l → Const (l.foldr (fun i N => (M i).tens N) (HermLB.triv p)) (l.map c).sum) ∧
    (i₀ ∈ l → ∃ π, Refines (l.foldr (fun i N => (M i).tens N) (HermLB.triv p)) L π (l.map c).sum) := by sorry
