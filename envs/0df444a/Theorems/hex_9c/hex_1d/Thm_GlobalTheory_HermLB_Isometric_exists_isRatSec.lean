-- Prove2me | Theorems.hex_9c.hex_1d.Thm_GlobalTheory_HermLB_Isometric_exists_isRatSec
-- name    : GlobalTheory.HermLB.Isometric.exists_isRatSec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:52:49.085174+00:00
-- url     : https://prove2.me/theorems/9c1dc3a0-a023-5fa9-8120-8cc90b2b1a60
-- title:
--   Isometric: exists is Rat Sec
-- statement:
--   The Isometric construction uses the exists is Rat Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean#L424-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean#L424-L463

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
open GlobalTheory.HermLB
variable {L M : HermLB p} {D : ℕ}

theorem GlobalTheory.HermLB.Isometric.exists_isRatSec [IsIntegral X] (h : L.Isometric M) {r : L.B.ι → X.functionFieldˣ}
    (hr : IsRatSec L.B r) : ∃ (r' : M.B.ι → X.functionFieldˣ) (hr' : IsRatSec M.B r'), M.div hr' = L.div hr ∧
      ∀ σ, Set.EqOn (logNorm (M.φ σ) r') (logNorm (L.φ σ) r) (offSupp p σ (L.div hr)) := by sorry
