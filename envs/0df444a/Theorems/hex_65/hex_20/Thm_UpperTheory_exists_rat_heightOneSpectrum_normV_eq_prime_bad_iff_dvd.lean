-- Prove2me | Theorems.hex_65.hex_20.Thm_UpperTheory_exists_rat_heightOneSpectrum_normV_eq_prime_bad_iff_dvd
-- name    : UpperTheory.exists_rat_heightOneSpectrum_normV_eq_prime_bad_iff_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:56:22.644195+00:00
-- url     : https://prove2.me/theorems/6520fe3d-da29-5053-b495-ab43d9e450b8
-- title:
--   Upper Theory: exists rat height One Spectrum norm V eq prime bad iff dvd
-- statement:
--   The Upper Theory construction uses the exists rat height One Spectrum norm V eq prime bad iff dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsRatHeightOneSpectrumNormVEqPrimeBadIffDvd.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsRatHeightOneSpectrumNormVEqPrimeBadIffDvd.lean#L7-L25

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_c4.hex_10.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatHeightOneSpectrumNormVEqPrimeBadIffDvd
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
open scoped Classical ComplexOrder

theorem UpperTheory.exists_rat_heightOneSpectrum_normV_eq_prime_bad_iff_dvd :
    ∀ (p N : ℕ), p.Prime → ∃ v : H.P ℚ, normV v = p ∧ (Bad N v ↔ p ∣ N) := by sorry
