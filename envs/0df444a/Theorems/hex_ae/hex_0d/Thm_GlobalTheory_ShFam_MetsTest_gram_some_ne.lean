-- Prove2me | Theorems.hex_ae.hex_0d.Thm_GlobalTheory_ShFam_MetsTest_gram_some_ne
-- name    : GlobalTheory.ShFam.MetsTest.gram_some_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:54.607007+00:00
-- url     : https://prove2.me/theorems/ae0d4226-57a9-579a-8e34-44f48c300ccd
-- title:
--   Mets Test: gram some ne
-- statement:
--   The Mets Test construction uses the gram some ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TendstoCutWt.lean#L113-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TendstoCutWt.lean#L113-L128

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad GlobalTheory.ShFam ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TrueGeo
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetsTest
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
  {σ σ' : κ.c.F →+* ℂ} {y : CxPts (genStr s.T.Z) σ}

theorem GlobalTheory.ShFam.MetsTest.gram_some_ne {R : ℝ} (hR : 2 ≤ R) (hy : ¬ LiesIn y (genBd s.T.Z)) (hr : x.r σ y ≤ R ^ 2)
    (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (t : D.what₂.Tau)
    (h : x.gram y g (DV.tauEmb D t) ≠ (x.hodge σ).gram y g _) :
    (x.eigMetAt σ (some R)).gram y g (DV.tauEmb D t) ≠ x.gram y g _ ∧
      (x.eigMetAt σ (some R)).gram y g (DV.tauEmb D t) ≠ (x.hodge σ).gram y g _ := by sorry
