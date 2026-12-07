-- Prove2me | Theorems.hex_5a.hex_e1.Thm_GlobalTheory_CompanionTheory_RankinSelberg_LiftLevel_mem_Gamma0Level_of_places
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.mem_Gamma0Level_of_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:29.345628+00:00
-- url     : https://prove2.me/theorems/5ae1b779-8033-5975-a4ad-17c408e2bec0
-- title:
--   Lift Level: mem Gamma0 Level of places
-- statement:
--   The Lift Level construction uses the mem Gamma0 Level of places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevelCharacter.lean#L76-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevelCharacter.lean#L76-L97

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_cd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel

theorem GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.mem_Gamma0Level_of_places (N : ℕ) [NeZero N] (u : AdelicGLn.FiniteAdelicGL ℚ 2)
    (hint : ∀ v : Pl, glAt v u ∈ integralGL (Qv v) 2)
    (hlev : ∀ v : Pl, ((N : Qv v))⁻¹ * glAt v u 1 0 ∈ 𝒪[Qv v]) : u ∈ Gamma0Level N := by sorry
