-- Prove2me | Theorems.hex_49.hex_83.Thm_GlobalTheory_CompanionTheory_CuspGA_unip1
-- name    : GlobalTheory.CompanionTheory.CuspGA.unip1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:58.137941+00:00
-- url     : https://prove2.me/theorems/49837d5b-9b28-57fd-9316-ed307c34ff21
-- title:
--   Cusp GA: unip1
-- statement:
--   The Cusp GA construction uses the unip1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L63-L71

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_7b.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremCuspidality
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GlobalTheory.CompanionTheory.CuspGA.unip1 (y : Fin 2 → 𝔸[ℚ]) :
    (unipGL (fun p => y ((Equiv.ofBijective pos1 first_position_bijective).symm p)) : G3) = uni (y 0) (y 1) 0 := by sorry
