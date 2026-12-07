-- Prove2me | Theorems.hex_a4.hex_e8.Thm_GlobalTheory_CompanionTheory_SphStd_isStd_psiF_inv
-- name    : GlobalTheory.CompanionTheory.SphStd.isStd_psiF_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:29.507545+00:00
-- url     : https://prove2.me/theorems/a4e86180-93ac-50c7-8155-188770553e0f
-- title:
--   Sph Std: is Std psi F inv
-- statement:
--   The Sph Std construction uses the is Std psi F inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AddCharConductorInv.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AddCharConductorInv.lean#L43-L44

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

theorem GlobalTheory.CompanionTheory.SphStd.isStd_psiF_inv : ∀ v : Ad3.Pl, Ad3.IsStd (Ad3.GP.psiF v)⁻¹ := by sorry
