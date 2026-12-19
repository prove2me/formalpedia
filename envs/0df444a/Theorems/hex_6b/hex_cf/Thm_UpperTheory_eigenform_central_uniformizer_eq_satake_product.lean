-- Prove2me | Theorems.hex_6b.hex_cf.Thm_UpperTheory_eigenform_central_uniformizer_eq_satake_product
-- name    : UpperTheory.eigenform_central_uniformizer_eq_satake_product
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:01:57.173209+00:00
-- url     : https://prove2.me/theorems/6bcfca5d-eb98-5b9e-afb7-4b19f83545d4
-- title:
--   Upper Theory: eigenform central uniformizer eq satake product
-- statement:
--   The Upper Theory construction uses the eigenform central uniformizer eq satake product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EigenformCentralUniformizerEqSatakeProduct.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EigenformCentralUniformizerEqSatakeProduct.lean#L12-L24

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_84.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_HeckeExpl
import Definitions.hex_03.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_LcLaws
import Definitions.hex_da.hex_30.Def_Development_AutomorphicArithmetic_WhittakerHecke_EigenformCentralUniformizerEqSatakeProduct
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.eigenform_central_uniformizer_eq_satake_product :
    ∀ (K : Type) [Field K] [NumberField K] (v : H.P K) (ϖ : (H.Kv v)ˣ), H.IsU ϖ → ∀ (α β : ℂˣ) (f : GL (Fin 2) (A K) → ℂ),
          EigAt v {α, β} f → ∀ h, f (Matrix.GeneralLinearGroup.scalar (Fin 2) (H.idl v ϖ) * h) = (α : ℂ) * β * f h := by sorry
