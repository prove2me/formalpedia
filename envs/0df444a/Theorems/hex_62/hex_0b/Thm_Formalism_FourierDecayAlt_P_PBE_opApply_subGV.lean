-- Prove2me | Theorems.hex_62.hex_0b.Thm_Formalism_FourierDecayAlt_P_PBE_opApply_subGV
-- name    : Formalism.FourierDecayAlt.P.PBE.opApply_subGV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:34:17.668173+00:00
-- url     : https://prove2.me/theorems/620b4cca-5e02-51b0-95ed-b43bd4706583
-- title:
--   PBE: op Apply sub GV
-- statement:
--   The PBE construction uses the op Apply sub GV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L311-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L311-L323

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBE.opApply_subGV (Θ : B.DiffOp k r Wp Wq) {o : ℕ} (ho : ∀ T ∈ Θ, T.word.length ≤ o)
    {F₁ F₂ : B.Mat k r → (Wq →L[ℂ] Wp)} (h₁ : B.CkOn (o : ℕ∞) (B.GV k r) F₁) (h₂ : B.CkOn (o : ℕ∞) (B.GV k r) F₂) :
    ∀ g ∈ B.GV k r, B.opApply Θ (F₁ - F₂) g = B.opApply Θ F₁ g - B.opApply Θ F₂ g := by sorry
