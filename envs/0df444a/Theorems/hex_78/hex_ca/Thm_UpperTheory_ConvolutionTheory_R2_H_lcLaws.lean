-- Prove2me | Theorems.hex_78.hex_ca.Thm_UpperTheory_ConvolutionTheory_R2_H_lcLaws
-- name    : UpperTheory.ConvolutionTheory.R2.H.lcLaws
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:43:07.102917+00:00
-- url     : https://prove2.me/theorems/78ca92bf-af5e-5a80-9860-29e5bcc9e991
-- title:
--   H: lc Laws
-- statement:
--   The H construction uses the lc Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/LcLaws.lean#L10-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/LcLaws.lean#L10-L86

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
import Definitions.hex_03.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_LcLaws
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.H.lcLaws :
    ∀ (K : Type) [Field K] [NumberField K] (v : P K), (∀ b, lc v (nL b) = gl (nU (sg v b))) ∧ (∀ a, lc v (dL a a⁻¹) = gl (mD (idl v a))) ∧ (∀ t, lc v (dL 1 t) = dM (idl v t)) ∧
      (∀ a, lc v (dL a 1) = aE (idl v a)) ∧ (∀ a, lc v (dL a a) = Matrix.GeneralLinearGroup.scalar (Fin 2) (idl v a)) ∧
      (∀ y, Matrix.GeneralLinearGroup.map (cp v) (lc v y) = y) ∧
      ∀ (g : GL (Fin 2) (A K)) y, lc v y * g = g * lc v ((Matrix.GeneralLinearGroup.map (cp v) g)⁻¹ * y * Matrix.GeneralLinearGroup.map (cp v) g) := by sorry
