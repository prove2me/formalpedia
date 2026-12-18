-- Prove2me | Theorems.hex_c9.hex_00.Thm_GlobalTheory_ThKDer_hasDerivAt_I
-- name    : GlobalTheory.ThKDer.hasDerivAt_I
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:23:14.925979+00:00
-- url     : https://prove2.me/theorems/c900a4d9-019a-56d9-98c8-f93094ce8840
-- title:
--   Th KDer: has Deriv At I
-- statement:
--   The Th KDer construction uses the has Deriv At I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralSmoothAlongRealLines.lean#L133-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralSmoothAlongRealLines.lean#L133-L166

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_75.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieDerivativePolynomialFockSeesawStatement
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_0a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineActionDerivativePureTensorStatement
import Definitions.hex_de.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamilyStatement
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralSmoothAlongRealLines
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThKDer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.ThKDer.hasDerivAt_I (hKP : GlobalTheory.ThK.KP) (hT : IsTriple B G X om om') {γ : Multiplicative ℝ →* UA σ G.W.J}
    (hγ : γ ∈ Lines σ G.W) {Φ₀ Φ₁ Φ₂} (h0 : Φ₀ ∈ GlobalTheory.ThK.PolData B G.M) (h1 : Φ₁ ∈ GlobalTheory.ThK.PolData B G.M)
    (h2 : Φ₂ ∈ GlobalTheory.ThK.PolData B G.M)
    (d1 : ∀ g h, HasDerivAt (fun s : ℝ => theta om Φ₀ g (h * γ (Multiplicative.ofAdd s))) (theta om Φ₁ g h) 0)
    (d2 : ∀ g h, HasDerivAt (fun s : ℝ => theta om Φ₁ g (h * γ (Multiplicative.ofAdd s))) (theta om Φ₂ g h) 0)
    (h : UA σ G.W.J) :
    HasDerivAt (fun s : ℝ => G.M.I om Φ₀ (h * γ (Multiplicative.ofAdd s))) (G.M.I om Φ₁ h) 0 := by sorry
