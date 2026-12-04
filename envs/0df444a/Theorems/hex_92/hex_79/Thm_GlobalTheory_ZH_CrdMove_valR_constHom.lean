-- Prove2me | Theorems.hex_92.hex_79.Thm_GlobalTheory_ZH_CrdMove_valR_constHom
-- name    : GlobalTheory.ZH.CrdMove.valR_constHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:14.902612+00:00
-- url     : https://prove2.me/theorems/92799821-b633-571a-99c1-de46238c2b0a
-- title:
--   Crd Move: val R const Hom
-- statement:
--   The Crd Move construction uses the val R const Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValRConstHom.lean#L205-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValRConstHom.lean#L205-L216

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}

theorem GlobalTheory.ZH.CrdMove.valR_constHom {K : Type} [CommRing K] (π : Y ⟶ Sp K) (x : Sp R ⟶ Y) (ψ : K →+* R) (hx : x ≫ π = spMap ψ)
    (U : Y.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (a : K) : valHom x U h (constHom π U a) = ψ a := by sorry
