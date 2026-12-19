-- Prove2me | Theorems.hex_a3.hex_07.Thm_UpperTheory_zeta_integral_eq_zero_of_mem_maximal_compact_not_mem_level
-- name    : UpperTheory.zeta_integral_eq_zero_of_mem_maximal_compact_not_mem_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:15:14.899016+00:00
-- url     : https://prove2.me/theorems/a307b6d6-ec3e-5daa-855b-f70aee8deaa6
-- title:
--   Upper Theory: zeta integral eq zero of mem maximal compact not mem level
-- statement:
--   The Upper Theory construction uses the zeta integral eq zero of mem maximal compact not mem level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ZetaIntegralEqZeroOfMemMaximalCompactNotMemLevel.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ZetaIntegralEqZeroOfMemMaximalCompactNotMemLevel.lean#L33-L54

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_2c.hex_84.Def_Development_AutomorphicArithmetic_WhittakerHecke_ZetaIntegralEqZeroOfMemMaximalCompactNotMemLevel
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

theorem UpperTheory.zeta_integral_eq_zero_of_mem_maximal_compact_not_mem_level :
    ∀ (N : ℕ), 0 < N → ∀ (p : MvPolynomial (Fin 2) ℂ) (s : ℂ), ∀ k ∈ KK ℚ, k ∉ SS N → Zr N p s k = 0 := by sorry
