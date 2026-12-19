-- Prove2me | Theorems.hex_97.hex_1f.Thm_UpperTheory_ConvolutionTheory_Sph_normRam
-- name    : UpperTheory.ConvolutionTheory.Sph.normRam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:53:07.945629+00:00
-- url     : https://prove2.me/theorems/971fb00d-878e-547a-8ac8-9e18e5af17d5
-- title:
--   Sph: norm Ram
-- statement:
--   The Sph construction uses the norm Ram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/NormRam.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/NormRam.lean#L36-L62

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_RamDefs
import Definitions.hex_da.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NormRam
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrime
import Definitions.hex_12.hex_72.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_NormRam
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_51.hex_32.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_normRam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory.ConvolutionTheory.Sph

theorem UpperTheory.ConvolutionTheory.Sph.normRam :
    UpperTheory.ConvolutionTheory.Sph.NormRam := by sorry
