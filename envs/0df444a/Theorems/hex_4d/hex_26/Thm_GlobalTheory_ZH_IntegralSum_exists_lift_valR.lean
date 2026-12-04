-- Prove2me | Theorems.hex_4d.hex_26.Thm_GlobalTheory_ZH_IntegralSum_exists_lift_valR
-- name    : GlobalTheory.ZH.IntegralSum.exists_lift_valR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:17.851517+00:00
-- url     : https://prove2.me/theorems/4d26245a-4452-5f1f-8204-ddeacc6b0f84
-- title:
--   Integral Sum: exists lift val R
-- statement:
--   The Integral Sum construction uses the exists lift val R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteValues.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteValues.lean#L15-L29

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.IntegralSum
open GlobalTheory.FormalValue Filter Topology

theorem GlobalTheory.ZH.IntegralSum.exists_lift_valR {O T : Type} [CommRing O] [IsLocalRing O] [CommRing T] [IsLocalRing T] (π : O →+* T)
    [IsLocalHom π] {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (c : Sp O ⟶ X) (ce : Sp T ⟶ Y)
    (h : ce ≫ i = spMap π ≫ c) (U : Y.Opens) (hU : ⊤ ≤ ce ⁻¹ᵁ U) (f : Γ(Y, U)) :
    ∃ (U' : X.Opens) (f' : Γ(X, U')), ⊤ ≤ c ⁻¹ᵁ U' ∧ π (valR c U' f') = valR ce U f := by sorry
