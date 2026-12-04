-- Prove2me | Theorems.hex_75.hex_0a.Thm_GlobalTheory_ArInt_isometric_comb_comb
-- name    : GlobalTheory.ArInt.isometric_comb_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:52:48.320889+00:00
-- url     : https://prove2.me/theorems/750a9538-9bb3-5c5c-bc1c-3d33818f3288
-- title:
--   Ar Int: isometric comb comb
-- statement:
--   The Ar Int construction uses the isometric comb comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean#L367-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean#L367-L371

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.ArInt
open HermLB
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.ArInt.isometric_comb_comb {κ : Type} [Fintype κ] (L : ι → HermLB p) (A : κ → ι → ℤ) (m : κ → ℤ) :
    (comb L fun i => ∑ j, m j * A j i).Isometric (comb (fun j => comb L (A j)) m) := by sorry
