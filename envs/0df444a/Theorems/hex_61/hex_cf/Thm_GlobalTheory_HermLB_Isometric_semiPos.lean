-- Prove2me | Theorems.hex_61.hex_cf.Thm_GlobalTheory_HermLB_Isometric_semiPos
-- name    : GlobalTheory.HermLB.Isometric.semiPos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:43:05.757828+00:00
-- url     : https://prove2.me/theorems/61cf3901-60e5-572b-a274-b64da2096e87
-- title:
--   Isometric: semi Pos
-- statement:
--   The Isometric construction uses the semi Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemipositiveOfIsometric.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemipositiveOfIsometric.lean#L16-L27

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_d1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveOfIsometric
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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts
open GlobalTheory
open GlobalTheory.HermLB

theorem GlobalTheory.HermLB.Isometric.semiPos : ∀ {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
    (L M : GlobalTheory.HermLB p) (D : ℕ), L.Isometric M → L.SemiPos D → M.SemiPos D := by sorry
