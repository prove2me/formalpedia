-- Prove2me | Theorems.hex_a0.hex_eb.Thm_GlobalTheory_TransUnit_quadQ_map
-- name    : GlobalTheory.TransUnit.quadQ_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:22:21.988135+00:00
-- url     : https://prove2.me/theorems/a0ebb900-1ee6-50ae-9030-e07ced25ec88
-- title:
--   Trans Unit: quad Q map
-- statement:
--   The Trans Unit construction uses the quad Q map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SmallPointsSubstitutionAlgHomSinglePoint.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SmallPointsSubstitutionAlgHomSinglePoint.lean#L66-L71

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModule
import Definitions.hex_50.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScale
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPref
import Definitions.hex_2a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TruncationFramesLocalSeries
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts
open GlobalTheory GlobalTheory.TransUnit
variable {Γ Γ' U U' : Type*} [CommGroup Γ] [CommGroup Γ'] [CommGroup U] [CommGroup U']

theorem GlobalTheory.TransUnit.quadQ_map (P : Γ →* Γ') (g : U →* U') {p₁ p₂ : Γ → Γ → Γ → U} {p₁' p₂' : Γ' → Γ' → Γ' → U'} {w : Γ → Γ}
    {w' : Γ' → Γ'} (hw : ∀ x, w' (P x) = P (w x)) (h₁ : ∀ x y z, p₁' (P x) (P y) (P z) = g (p₁ x y z))
    (h₂ : ∀ x y z, p₂' (P x) (P y) (P z) = g (p₂ x y z)) (x y z : Γ) :
    quadQ p₁' p₂' w' (P x) (P y) (P z) = g (quadQ p₁ p₂ w x y z) := by sorry
