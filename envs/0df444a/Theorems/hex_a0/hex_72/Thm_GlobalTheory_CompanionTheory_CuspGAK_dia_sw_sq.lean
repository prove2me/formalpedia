-- Prove2me | Theorems.hex_a0.hex_72.Thm_GlobalTheory_CompanionTheory_CuspGAK_dia_sw_sq
-- name    : GlobalTheory.CompanionTheory.CuspGAK.dia_sw_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:54.408119+00:00
-- url     : https://prove2.me/theorems/a072f989-e89f-5eaa-8ae0-be104b2390be
-- title:
--   Cusp GAK: dia sw sq
-- statement:
--   The Cusp GAK construction uses the dia sw sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L87-L92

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

theorem GlobalTheory.CompanionTheory.CuspGAK.dia_sw_sq : AdelicGLn.diagonal K 3 (swR K) * AdelicGLn.diagonal K 3 (swR K) = 1 := by sorry
