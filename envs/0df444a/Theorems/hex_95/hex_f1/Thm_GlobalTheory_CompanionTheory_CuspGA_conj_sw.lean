-- Prove2me | Theorems.hex_95.hex_f1.Thm_GlobalTheory_CompanionTheory_CuspGA_conj_sw
-- name    : GlobalTheory.CompanionTheory.CuspGA.conj_sw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:51.365507+00:00
-- url     : https://prove2.me/theorems/95f1e6b5-637d-5a98-88ef-34b9402ea6ad
-- title:
--   Cusp GA: conj sw
-- statement:
--   The Cusp GA construction uses the conj sw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L80-L83

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_7b.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremCuspidality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure)
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGA

theorem GlobalTheory.CompanionTheory.CuspGA.conj_sw (x y : 𝔸[ℚ]) : dia sw * uni x y 0 * dia sw = lowM x * uni 0 0 y := by sorry
