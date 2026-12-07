-- Prove2me | Theorems.hex_9d.hex_4e.Thm_GlobalTheory_CompanionTheory_AdelicIntegral_exists_finset_finAt_mem_integralGL
-- name    : GlobalTheory.CompanionTheory.AdelicIntegral.exists_finset_finAt_mem_integralGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:25.305409+00:00
-- url     : https://prove2.me/theorems/9d4eec1b-1e0d-56bd-9520-28fbc9d5cd07
-- title:
--   Adelic Integral: exists finset fin At mem integral GL
-- statement:
--   The Adelic Integral construction uses the exists finset fin At mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinsetFinAtMemIntegralGL.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinsetFinAtMemIntegralGL.lean#L13-L19

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicIntegral

theorem GlobalTheory.CompanionTheory.AdelicIntegral.exists_finset_finAt_mem_integralGL :
    ∀ h : Ad3.R.G2, ∃ S : Finset Ad3.Pl, ∀ v ∉ S,
      GroundTheory.Automorphic.Reduction.finAt v h ∈ GroundTheory.Automorphic.GLnLocal.integralGL (Ad3.Qv v) 2 := by sorry
