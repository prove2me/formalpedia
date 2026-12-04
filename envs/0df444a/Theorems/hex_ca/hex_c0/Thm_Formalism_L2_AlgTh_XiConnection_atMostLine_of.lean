-- Prove2me | Theorems.hex_ca.hex_c0.Thm_Formalism_L2_AlgTh_XiConnection_atMostLine_of
-- name    : Formalism.L2.AlgTh.XiConnection.atMostLine_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:15:30.994492+00:00
-- url     : https://prove2.me/theorems/cac0b2e6-7740-534b-ace5-0030e09a80f8
-- title:
--   Xi Connection: at Most Line of
-- statement:
--   The Xi Connection construction uses the at Most Line of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/XiConn.lean#L243-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/XiConn.lean#L243-L270

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)

theorem Formalism.L2.AlgTh.XiConnection.atMostLine_of (a₀ : ℕ) (b₀ c₀ : ℤ) (dK : ℕ) (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ) (hlam : lam ≠ 0)
    (hcm : CmOK a₀ b₀ c₀ dK) (n : Type) [Fintype n] [DecidableEq n] (h : Matrix n n ℂ) (Λ : AddSubgroup (n → ℂ))
    (hSD : IsSelfDual (matH h) Λ) (hSt : ∀ x ∈ Λ, Formalism.L2.Th1.F.cmTheta b₀ dK • x ∈ Λ)
    (θ : (n → ℂ) → ℂ) (hθ : θ ∈ Th (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) Λ) (hθ0 : θ ≠ 0)
    (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (hLN : LocNorm a₀ b₀ dK ha hdK lam hlam h Λ θ p ι) :
    Formalism.L2.Th1.H.AtMostLine (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) Λ := by sorry
