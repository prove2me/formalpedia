-- Prove2me | Theorems.hex_7d.hex_3d.Thm_GlobalTheory_CompanionTheory_RankinHecke_identity_mem_local_congruence
-- name    : GlobalTheory.CompanionTheory.RankinHecke.identity_mem_local_congruence
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:27.323368+00:00
-- url     : https://prove2.me/theorems/7d3d0db4-ba74-5211-b2ba-029d39dde06b
-- title:
--   Rankin Hecke: identity mem local congruence
-- statement:
--   The Rankin Hecke construction uses the identity mem local congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L342-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L342-L344

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinHecke.identity_mem_local_congruence (n : ℕ) (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    GammaZeroLevelMembership n (1 : GL (Fin 2) F) 1 := by sorry
