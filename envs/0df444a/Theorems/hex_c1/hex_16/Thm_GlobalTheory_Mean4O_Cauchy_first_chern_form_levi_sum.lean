-- Prove2me | Theorems.hex_c1.hex_16.Thm_GlobalTheory_Mean4O_Cauchy_first_chern_form_levi_sum
-- name    : GlobalTheory.Mean4O.Cauchy.first_chern_form_levi_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:29.03037+00:00
-- url     : https://prove2.me/theorems/c1165fee-ecdb-52a1-bd6c-1668fb409932
-- title:
--   Cauchy: first chern form levi sum
-- statement:
--   The Cauchy construction uses the first chern form levi sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyRegularityCauchyEstimate.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyRegularityCauchyEstimate.lean#L93-L102

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cauchy

theorem GlobalTheory.Mean4O.Cauchy.first_chern_form_levi_sum {e : ℕ} {M : Man e} (K : Calc M) (v a : K.V) (s : ℝ) (g : M.Fun) (hg : M.Smooth g) (σ : Fin (M.n + 1))
    {P Q : LocPot (M.X σ)} (hP : IsPotential (M.A σ) P) (hQ : IsPotential (M.A σ) Q)
    (hv : LeviEq (M.A σ) (K.c1 v σ) P) (ha : LeviEq (M.A σ) (K.c1 a σ) Q) :
    LeviEq (M.A σ) (K.c1 (v + s • a + K.ar g) σ) (P + Q.rsmul s + LocPot.ofFun (g σ)) := by sorry
