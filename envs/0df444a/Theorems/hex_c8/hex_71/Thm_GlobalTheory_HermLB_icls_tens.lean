-- Prove2me | Theorems.hex_c8.hex_71.Thm_GlobalTheory_HermLB_icls_tens
-- name    : GlobalTheory.HermLB.icls_tens
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:52:47.301082+00:00
-- url     : https://prove2.me/theorems/c8713459-83c4-58ef-8587-9cb88f789fa6
-- title:
--   Herm LB: icls tens
-- statement:
--   The Herm LB construction uses the icls tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean#L308-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean#L308-L308

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.HermLB
variable {L M N L' M' : HermLB p}
variable (L M N)
variable {L M N}

theorem GlobalTheory.HermLB.icls_tens (L M : HermLB p) : (L.tens M).icls = L.icls + M.icls := by sorry
