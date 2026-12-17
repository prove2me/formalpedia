-- Prove2me | Theorems.hex_6c.hex_3b.Thm_GlobalTheory_CurveRootGeometry_psum_root
-- name    : GlobalTheory.CurveRootGeometry.psum_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:47:37.60496+00:00
-- url     : https://prove2.me/theorems/6c3b5a0d-05fb-59c2-a896-62723796fd74
-- title:
--   Curve Root Geometry: psum root
-- statement:
--   The Curve Root Geometry construction uses the psum root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomOfCurve.lean#L150-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomOfCurve.lean#L150-L168

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Definitions.hex_3b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataOfCurveData
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_04.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfCurve
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistEigen
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CurveRootGeometry

theorem GlobalTheory.CurveRootGeometry.psum_root {T : Type} [Fintype T] {N j : ℕ} (hj : j ≤ N) (r : T → Fin N → ℝ) (τ : T) (a b : ℕ → ℝ)
    (h : ∀ x : Fin N, r τ x = if (x : ℕ) < j then a x else -b (N - 1 - x)) (n : ℕ) (hn : n ≤ N) :
    (n ≤ j → PowerSumSmul.psum r τ n = ∑ m ∈ Finset.range n, a m) ∧
      (j ≤ n → PowerSumSmul.psum r τ n = ∑ m ∈ Finset.range j, a m - ∑ m ∈ Finset.range (N - j), b m +
        ∑ m ∈ Finset.range (N - n), b m) := by sorry
