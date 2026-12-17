-- Prove2me | Theorems.hex_a1.hex_11.Thm_GlobalTheory_ShFam_MetsTest_comparison
-- name    : GlobalTheory.ShFam.MetsTest.comparison
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:38:57.17424+00:00
-- url     : https://prove2.me/theorems/a1118373-a92d-56c0-aefb-a8a5a5d66612
-- title:
--   Mets Test: comparison
-- statement:
--   The Mets Test construction uses the comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TendstoCutWt.lean#L97-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TendstoCutWt.lean#L97-L111

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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

theorem GlobalTheory.ShFam.MetsTest.comparison {C : ℝ} (h : x.IsMuExp C) (hy : ¬ LiesIn y (genBd s.T.Z)) (R : ℝ)
    (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (t : D.what₂.Tau) (v : Fin (S.Dw.mult (DV.tauEmb D t)) → ℂ) :
    x.r σ y ^ (-C) * (star v ⬝ᵥ x.gram y g _ *ᵥ v).re ≤ (star v ⬝ᵥ (x.eigMetAt σ (some R)).gram y g _ *ᵥ v).re ∧
      (star v ⬝ᵥ (x.eigMetAt σ (some R)).gram y g _ *ᵥ v).re ≤ x.r σ y ^ C * (star v ⬝ᵥ x.gram y g _ *ᵥ v).re := by sorry
