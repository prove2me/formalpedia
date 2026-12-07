-- Prove2me | Theorems.hex_89.hex_cb.Thm_GlobalTheory_CompanionTheory_SphFUnr_indicator_integers_mem_SBE
-- name    : GlobalTheory.CompanionTheory.SphFUnr.indicator_integers_mem_SBE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:32:26.757227+00:00
-- url     : https://prove2.me/theorems/89cb6579-334f-5b79-aa5b-7cc35cc66b53
-- title:
--   Sph FUnr: indicator integers mem SBE
-- statement:
--   The Sph FUnr construction uses the indicator integers mem SBE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldSphericalVectorTheta.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldSphericalVectorTheta.lean#L13-L29

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
import Definitions.hex_cf.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldSphericalVectorTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphFUnr

theorem GlobalTheory.CompanionTheory.SphFUnr.indicator_integers_mem_SBE (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] :
    IsLocallyConstant (Set.indicator {x : E | x ∈ 𝒪[E]} (1 : E → ℂ)) ∧
      HasCompactSupport (Set.indicator {x : E | x ∈ 𝒪[E]} (1 : E → ℂ)) := by sorry
