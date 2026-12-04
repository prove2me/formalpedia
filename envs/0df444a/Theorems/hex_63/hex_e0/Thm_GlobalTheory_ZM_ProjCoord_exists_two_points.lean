-- Prove2me | Theorems.hex_63.hex_e0.Thm_GlobalTheory_ZM_ProjCoord_exists_two_points
-- name    : GlobalTheory.ZM.ProjCoord.exists_two_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:42:19.263188+00:00
-- url     : https://prove2.me/theorems/63e01d1a-96c3-524c-be50-340ecaa2bbdc
-- title:
--   Proj Coord: exists two points
-- statement:
--   The Proj Coord construction uses the exists two points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ModuliSpaces/ExistsTwoPoints.lean#L158-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ModuliSpaces/ExistsTwoPoints.lean#L158-L175

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MvPolynomial TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.ProjCoord
variable {R : Type} [CommRing R] {N : ℕ} {A : Type} [CommRing A] {Y : Scheme.{0}}

theorem GlobalTheory.ZM.ProjCoord.exists_two_points {g n N' M : ℕ} (e : Ix g (N' ^ 2) ≃ Fin (M + 1)) (a : Ix g (N' ^ 2)) (ha : a ≠ 0) :
    ∃ x y : Sp ℚ ⟶ (mmBot ℚ g n N' e).MM, x ≠ y := by sorry
