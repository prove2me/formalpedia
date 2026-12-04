-- Prove2me | Theorems.hex_9b.hex_30.Thm_Formalism_FourierDecayAlt_P_PBE_vecV_cut_op
-- name    : Formalism.FourierDecayAlt.P.PBE.vecV_cut_op
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:35:13.493677+00:00
-- url     : https://prove2.me/theorems/9b307b9b-6ab3-53e6-8ecc-8dbd2c53697a
-- title:
--   PBE: vec V cut op
-- statement:
--   The PBE construction uses the vec V cut op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L625-L734
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L625-L734

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Theorems.hex_ea.hex_69.Thm_NFOne_nf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.PBE.vecV_cut_op : ∃ c₃ : ℝ, ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (q : C.LPt) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (cut : ℕ → B.Mat k r → ℂ) (nf : ℕ) (fib : Fin nf → B.Mat k r → C6.EndH Wp Wq) (o κ : ℕ)
    (Dop : B.DiffOp k r Wp Wq) (ε₀ A₁ bF : ℝ),
    (∀ j, C6.FibBound Bs (fib j)) → C6.InDDPlus Bs fib ∅ o κ Dop → 0 < ε₀ →
    (∀ g, Gf k r Bs.z Bs.z' g < ε₀ → F g = 0) → B.CkOn ⊤ (B.GV k r) F → B.CCle A₁ o F bF →
    (∀ n g, cut n g = 1 - P.JCx2.pdPsi ((n : ℝ) + 1) g) →
    c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤
      A₁ - 1 - ((κ : ℝ) + 3 * ((r : ℝ) + 1) * o) →
    Tendsto (fun n => D.vecV Bs ν' m₀ (B.opApply Dop (fun g => cut n g • F g)) q) atTop
      (𝓝 (D.vecV Bs ν' m₀ (B.opApply Dop F) q)) := by sorry
