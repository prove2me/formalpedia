-- Prove2me | Theorems.hex_d2.hex_dd.Thm_GlobalTheory_Mean4O_OnModel_exists_herm
-- name    : GlobalTheory.Mean4O.OnModel.exists_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:56:34.838092+00:00
-- url     : https://prove2.me/theorems/d2dd4ceb-b19b-5282-83a1-62d90533eac3
-- title:
--   On Model: exists herm
-- statement:
--   The On Model construction uses the exists herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedOfIsAlgPt.lean#L172-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedOfIsAlgPt.lean#L172-L236

import Mathlib
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_a1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjectiveStatement
import Definitions.hex_88.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAtStatement
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightDualAndLinearCombStatement
import Definitions.hex_d2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquidistributionAverageOverOrbitStatement
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_ad.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEqStatement
import Definitions.hex_89.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntInvariantUnderConjugationStatement
import Definitions.hex_2b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntAddFunctionsStatement
import Definitions.hex_79.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericalIntersectionSmoothPullbackStatement
import Definitions.hex_8b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvariantNormPotentialCombStatement
import Definitions.hex_da.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSymmetricSmoothFunctionStatement
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedOfIsAlgPt
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_cc.hex_53.Thm_GlobalTheory_PeriodChart_exists_herm
import Theorems.hex_e6.hex_22.Thm_GlobalTheory_PeriodNonempty_exists_herm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.OnModel
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad
variable {D : D7} {O : Setup D} {A : SlopeTestRemainingChoices O.Y} {T : Real0 O.Y} {H : Ht O.Y}

theorem GlobalTheory.Mean4O.OnModel.exists_herm (h : O.Reads A T H) (hO : O.DualRef) (B : ℝ) (c : O.s.Comp) {P : Finset ℕ} (W : O.LatModel P c)
    (u : (T.M c).Fun) (hu : (T.M c).Smooth u)
    (hc : ∀ a a' x x', ((h.man c).pt a' x').1 = spMap (starRingEnd ℂ) ≫ ((h.man c).pt a x).1 → u a' x' = u a x)
    (n : Option (Option (D.what₂.Tau × Fin O.Y.N)) → ℤ) :
    ∃ N : HermLB (O.var c).str, ∀ (f : (T.M c).Fun) (g : ∀ σ : D.what₂.LL →+* ℂ, Pts (O.var c) σ → ℝ), (T.M c).Smooth f →
      (∀ a x, g ((h.man c).ε a) ((h.man c).pt a x) = f a x) → chInt N (Formalism.MainNotions.WeightThresholdDefs.dimY O.Y) g = ∑ a, mInt ((T.M c).A a)
        (fun _ => (T.K B c).c1 (∑ i, (n (some i) : ℝ) • T.gen B c W.mult i + (n none : ℝ) • (T.K B c).ar u) a) (f a) := by sorry
