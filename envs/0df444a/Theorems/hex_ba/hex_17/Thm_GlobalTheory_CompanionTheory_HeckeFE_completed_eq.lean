-- Prove2me | Theorems.hex_ba.hex_17.Thm_GlobalTheory_CompanionTheory_HeckeFE_completed_eq
-- name    : GlobalTheory.CompanionTheory.HeckeFE.completed_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:21.999636+00:00
-- url     : https://prove2.me/theorems/ba1739a5-bf33-5a84-82df-8e9f1161cad8
-- title:
--   Hecke FE: completed eq
-- statement:
--   The Hecke FE construction uses the completed eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HeckeTateFunctionalEquation.lean#L233-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HeckeTateFunctionalEquation.lean#L233-L248

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_22.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeCharacterConductorExponentStatement
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterInfinityTypeStatement
import Definitions.hex_ec.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterNotNormPowerStatement
import Definitions.hex_1b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeLFunctionEulerProductStatement
import Definitions.hex_a2.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAdditiveCharacterEqAdelicStatement
import Definitions.hex_b3.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteEpsilonFactorDependenceOnSStatement
import Definitions.hex_7a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HaarIntegralIntegersFiniteSumStatement
import Definitions.hex_3f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeGaussSumLocalTermStatement
import Definitions.hex_8c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeTateFunctionalEquation
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeFE
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I] {φ : I → E →+* ℂ} [IsTotallyComplex E] {χ : HChar E} {n : I → ℤ}

theorem GlobalTheory.CompanionTheory.HeckeFE.completed_eq (hφ : IsCMType φ) (hu : IsUnitary χ) (hi : Formalism.L2.Host.HChar.HasInf χ φ n) (hn : ∃ i, n i ≠ 0)
    (hu' : IsUnitary χ⁻¹) (s : ℂ) :
    conductorNormalizedCompletedLFunction χ hu s = (toHecke χ hu).rootNumber * ((toHecke χ hu).discrNormConductor : ℂ) ^ (1 / 2 - s) *
      conductorNormalizedCompletedLFunction χ⁻¹ hu' (1 - s) := by sorry
