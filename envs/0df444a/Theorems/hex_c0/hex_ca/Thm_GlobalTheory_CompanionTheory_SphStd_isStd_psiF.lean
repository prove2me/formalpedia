-- Prove2me | Theorems.hex_c0.hex_ca.Thm_GlobalTheory_CompanionTheory_SphStd_isStd_psiF
-- name    : GlobalTheory.CompanionTheory.SphStd.isStd_psiF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:37.212507+00:00
-- url     : https://prove2.me/theorems/c0ca6922-2523-51e4-b0b4-50d88c8611dd
-- title:
--   Sph Std: is Std psi F
-- statement:
--   The Sph Std construction uses the is Std psi F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AddCharConductorInv.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AddCharConductorInv.lean#L40-L41

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphStd

theorem GlobalTheory.CompanionTheory.SphStd.isStd_psiF (v : Ad3.Pl) : Ad3.IsStd (Ad3.GP.psiF v) := by sorry
