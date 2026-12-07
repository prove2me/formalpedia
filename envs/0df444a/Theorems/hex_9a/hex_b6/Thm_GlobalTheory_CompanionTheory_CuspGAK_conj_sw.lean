-- Prove2me | Theorems.hex_9a.hex_b6.Thm_GlobalTheory_CompanionTheory_CuspGAK_conj_sw
-- name    : GlobalTheory.CompanionTheory.CuspGAK.conj_sw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:38.612581+00:00
-- url     : https://prove2.me/theorems/9ab6a138-dedd-5af9-86fd-a3b223e989d0
-- title:
--   Cusp GAK: conj sw
-- statement:
--   The Cusp GAK construction uses the conj sw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L94-L99

import Mathlib
import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf
import Definitions.hex_26.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondPositionBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure)
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGAK
variable (K : Type) [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.CuspGAK.conj_sw (x y : 𝔸[K]) :
    AdelicGLn.diagonal K 3 (swR K) * uni x y 0 * AdelicGLn.diagonal K 3 (swR K) =
      lowR x * uni 0 0 y := by sorry
