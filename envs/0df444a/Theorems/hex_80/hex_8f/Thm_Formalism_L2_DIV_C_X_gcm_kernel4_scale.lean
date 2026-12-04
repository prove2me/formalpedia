-- Prove2me | Theorems.hex_80.hex_8f.Thm_Formalism_L2_DIV_C_X_gcm_kernel4_scale
-- name    : Formalism.L2.DIV.C.X.gcm_kernel4_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:36:53.018093+00:00
-- url     : https://prove2.me/theorems/808f296e-0260-5156-86f1-4860315c249e
-- title:
--   X: gcm kernel4 scale
-- statement:
--   The X construction uses the gcm kernel4 scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetCounting/ScaledNorms/GcmHostPf.lean#L199-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetCounting/ScaledNorms/GcmHostPf.lean#L199-L216

import Definitions.hex_f1.hex_a3.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_PlaceSeriesJetsOneLetterOrbits
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_e0.hex_37.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_ScaledNorms_GcmHostPf
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_0e.hex_1e.Thm_Formalism_L2_Th1_Top_frameExistsH
import Theorems.hex_d7.hex_05.Thm_Formalism_L2_Th1_Top_kappa_integral
import Theorems.hex_f3.hex_a8.Thm_Formalism_L2_Th1_Top_local_kappa_shape_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators ComplexConjugate
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.C Formalism.L2.DIV.C.X
open Formalism.L2.DIV Formalism.L2.DIV.C
open Formalism.L2.Th1.H (Sesq IsHerm IsSemiChar altE opU alphaQ qOf fixedBy dualLat IsReps sumU inter relIdx imgLat pow4
  slice stdH stdLat matH blk4 F0 prodFn kernel4 tens4 Th IsSelfDual IsIsom cmL)
open Formalism.L2.Th1.F (scalePair)
open Formalism.L2.Th1.Top (kappa_integral local_kappa_shape_holds frameExistsH)

theorem Formalism.L2.DIV.C.X.gcm_kernel4_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (ω₀ : ℂ) (r : ℝ) {n : Type} [Fintype n]
    [DecidableEq n] (Λ : AddSubgroup (n → ℂ)) (g : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ))
    (hβ : IsSemiChar (stdH L (Fin 4 × n)) (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ))
      (alphaQ r (stdH L (Fin 4 × n))))
    (hF : F0 L ω₀ (Fin 4 × n) ∈ fixedBy (stdH L (Fin 4 × n)) (alphaQ r (stdH L (Fin 4 × n))) (stdLat L (Fin 4 × n)))
    (hidx : relIdx (stdLat L (Fin 4 × n)) (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) ≠ 0)
    (z : Fin 4 × n → ℂ) :
    kernel4 (scalePair L c hc) (c * ω₀) (Λ.map (DistribSMul.toAddMonoidHom (n → ℂ) c))
      (alphaQ r (stdH (scalePair L c hc) (Fin 4 × n))) g z =
    kernel4 L ω₀ Λ (alphaQ r (stdH L (Fin 4 × n))) g (c⁻¹ • z) := by sorry
