-- Prove2me | Theorems.hex_6a.hex_9c.Thm_PositivityTheory_HtPt_Stight_BadRed_good_of_killed
-- name    : PositivityTheory.HtPt.Stight.BadRed.good_of_killed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:49:10.506653+00:00
-- url     : https://prove2.me/theorems/6a9c32da-bd27-5afa-bfed-a3995b7150a0
-- title:
--   Bad Red: good of killed
-- statement:
--   The Bad Red construction uses the good of killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/StightBad.lean#L491-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/StightBad.lean#L491-L505

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_de.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbFactorProdRetract
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_92.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrdersOfZmodPExtremesStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_30.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductTightHopfOrdersStatement
import Definitions.hex_ea.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TorsionPointsHopfOrderStatement
import Definitions.hex_4a.hex_cb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_StightBad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Stight PositivityTheory.HtPt.Stight.BadRed
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  (v : Valuation C NNReal) {R : Type} [CommRing R] [Algebra R C]
variable {p v}

theorem PositivityTheory.HtPt.Stight.BadRed.good_of_killed (L : ∀ (N : Type) [AddCommGroup N], Submodule R (N → C))
    (hv : v.Integers R) (hp : v (p : C) < 1)
    (hprod : ∀ d, L (ZMod p × (Fin d → ZMod p)) = tens (L (ZMod p)) (L (Fin d → ZMod p)))
    (htr : ∀ (N N' : Type) [AddCommGroup N] [AddCommGroup N'] (e : N ≃+ N'), trS (L N) e = L N')
    (h₁ : Good p v (ZMod p) (L (ZMod p))) (h₀ : Good p v (Fin 0 → ZMod p) (L (Fin 0 → ZMod p)))
    (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N] (hN : ∀ x : N, p • x = 0) :
    Good p v N (L N) := by sorry
