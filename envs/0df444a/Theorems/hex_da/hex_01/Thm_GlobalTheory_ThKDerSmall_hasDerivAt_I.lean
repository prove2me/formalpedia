-- Prove2me | Theorems.hex_da.hex_01.Thm_GlobalTheory_ThKDerSmall_hasDerivAt_I
-- name    : GlobalTheory.ThKDerSmall.hasDerivAt_I
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:04:35.352592+00:00
-- url     : https://prove2.me/theorems/da013a4d-9c34-5ee1-8ddb-9c274491ce80
-- title:
--   Th KDer Small: has Deriv At I
-- statement:
--   The Th KDer Small construction uses the has Deriv At I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftAlongRealLineBound.lean#L244-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftAlongRealLineBound.lean#L244-L277

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_fc.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineActionDerivativePureTensor
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_15.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsExtra
import Definitions.hex_57.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawUnfoldingPositive
import Definitions.hex_77.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAlongRealLineBound
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta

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
open GlobalTheory GlobalTheory.ThKDerSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.ThKDerSmall.hasDerivAt_I (hKP : GlobalTheory.ThK.KP) (hT : IsTriple B G X om om') {γ : Multiplicative ℝ →* UA σ G.W.J}
    (hγ : γ ∈ Lines σ G.W) {Φ₀ Φ₁ Φ₂} (h0 : Φ₀ ∈ G.M'.So B.ψ B.τ₁) (h1 : Φ₁ ∈ G.M'.So B.ψ B.τ₁)
    (h2 : Φ₂ ∈ G.M'.So B.ψ B.τ₁)
    (d1 : ∀ g h, HasDerivAt (fun s : ℝ => theta om' Φ₀ g (h * γ (Multiplicative.ofAdd s))) (theta om' Φ₁ g h) 0)
    (d2 : ∀ g h, HasDerivAt (fun s : ℝ => theta om' Φ₁ g (h * γ (Multiplicative.ofAdd s))) (theta om' Φ₂ g h) 0)
    (h : UA σ G.W.J) :
    HasDerivAt (fun s : ℝ => G.M'.I om' Φ₀ (h * γ (Multiplicative.ofAdd s))) (G.M'.I om' Φ₁ h) 0 := by sorry
