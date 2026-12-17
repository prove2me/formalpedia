-- Prove2me | Theorems.hex_6b.hex_41.Thm_GlobalTheory_FlagCell_differentiable_uni_apply
-- name    : GlobalTheory.FlagCell.differentiable_uni_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:20:07.260477+00:00
-- url     : https://prove2.me/theorems/6b417e70-b113-57bd-aa12-da2383db56d2
-- title:
--   Flag Cell: differentiable uni apply
-- statement:
--   The Flag Cell construction uses the differentiable uni apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionDifferentiable.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionDifferentiable.lean#L51-L59

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentTriangularFactor
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_ab.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionDifferentiable
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCell

theorem GlobalTheory.FlagCell.differentiable_uni_apply {m : ℕ} (k c : Fin m) :
    Differentiable ℂ fun x : Low m → ℂ => uni x k c := by sorry
