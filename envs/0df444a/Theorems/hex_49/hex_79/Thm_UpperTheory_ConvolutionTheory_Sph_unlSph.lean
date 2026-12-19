-- Prove2me | Theorems.hex_49.hex_79.Thm_UpperTheory_ConvolutionTheory_Sph_unlSph
-- name    : UpperTheory.ConvolutionTheory.Sph.unlSph
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T03:14:43.703688+00:00
-- url     : https://prove2.me/theorems/4979367a-2701-56e8-b650-04c1071a1aca
-- title:
--   Sph: unl Sph
-- statement:
--   The Sph construction uses the unl Sph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/UnlSph.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/UnlSph.lean#L72-L82

import Mathlib
import Definitions.hex_5a.hex_57.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_WeakStable
import Definitions.hex_6a.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_NoLinkRev
import Definitions.hex_9d.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_IsSmoothCharUnr
import Definitions.hex_02.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueCardEqAbsNorm
import Definitions.hex_37.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_UnlSph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.ThetaGL GlobalTheory.LocGL
open GlobalTheory.TypeTwo.PowIrrProof

theorem UpperTheory.ConvolutionTheory.Sph.unlSph :
    UpperTheory.ConvolutionTheory.Sph.UnlSph := by sorry
