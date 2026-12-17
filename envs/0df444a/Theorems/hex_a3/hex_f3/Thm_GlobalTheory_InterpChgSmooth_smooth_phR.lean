-- Prove2me | Theorems.hex_a3.hex_f3.Thm_GlobalTheory_InterpChgSmooth_smooth_phR
-- name    : GlobalTheory.InterpChgSmooth.smooth_phR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:06:32.631497+00:00
-- url     : https://prove2.me/theorems/a3f3db22-4ded-59f2-9922-31ca5a7defa5
-- title:
--   Interp Chg Smooth: smooth ph R
-- statement:
--   The Interp Chg Smooth construction uses the smooth ph R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialSmooth.lean#L19-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialSmooth.lean#L19-L40

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundary
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open scoped ContDiff
open GlobalTheory.Mean4 GlobalTheory.Mean4O

theorem GlobalTheory.InterpChgSmooth.smooth_phR : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ =>
    ∀ c u σ (R : ℝ), 2 ≤ R → ((T.M c).A σ).Smooth ((T.F c).phR R u σ) := by sorry
