-- Prove2me | Theorems.hex_4e.hex_8a.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_comp
-- name    : Formalism.FourierDecayAlt.P.TLB.radIs_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:50:03.294473+00:00
-- url     : https://prove2.me/theorems/4e8a0431-2e9f-5471-9af2-10896a2d9a1d
-- title:
--   TLB: rad Is comp
-- statement:
--   The TLB construction uses the rad Is comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftClosedUnderOperations.lean#L251-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftClosedUnderOperations.lean#L251-L268

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5a.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFacts
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_a6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVpic
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLB
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.TLB.radIs_comp (Pa : M.Par) (Bs : B.RealPlaceData Pa.k Pa.r Wp Wq) {Θ Θ₁ Θ₂ : B.DiffOp Pa.k Pa.r Wp Wq} {o : ℕ}
    {T₁ T₂ : Module.End ℂ (Q.RadSp Pa.k Pa.r Bs.z Bs.z' Bs.π Bs.π')}
    (hs : B.SmoothCoef (C6.domL Bs ∅) Θ) (hs₁ : B.SmoothCoef (C6.domL Bs ∅) Θ₁)
    (hs₂ : B.SmoothCoef (C6.domL Bs ∅) Θ₂)
    (hΘ : ∀ F : B.Mat Pa.k Pa.r → (Wq →L[ℂ] Wp), B.CkOn (o : ℕ∞) (B.GV Pa.k Pa.r) F →
      ∀ g ∈ C6.domL Bs ∅, B.opApply Θ F g = B.opApply Θ₁ (B.opApply Θ₂ F) g)
    (h₁ : TL.RadIs Pa Bs Θ₁ T₁) (h₂ : TL.RadIs Pa Bs Θ₂ T₂) : TL.RadIs Pa Bs Θ (T₁ * T₂) := by sorry
