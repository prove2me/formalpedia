-- Prove2me | Theorems.hex_5e.hex_b1.Thm_GlobalTheory_CompanionTheory_CuspGA_unip2
-- name    : GlobalTheory.CompanionTheory.CuspGA.unip2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:32.068854+00:00
-- url     : https://prove2.me/theorems/5eb1f011-ffb4-527e-aab1-ffd21f85a42f
-- title:
--   Cusp GA: unip2
-- statement:
--   The Cusp GA construction uses the unip2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L53-L61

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

theorem GlobalTheory.CompanionTheory.CuspGA.unip2 (y : Fin 2 → 𝔸[ℚ]) :
    (unipGL (fun p => y ((Equiv.ofBijective pos2 second_position_bijective).symm p)) : G3) = uni 0 (y 0) (y 1) := by sorry
