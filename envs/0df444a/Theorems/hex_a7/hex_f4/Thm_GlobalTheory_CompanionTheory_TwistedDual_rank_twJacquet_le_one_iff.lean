-- Prove2me | Theorems.hex_a7.hex_f4.Thm_GlobalTheory_CompanionTheory_TwistedDual_rank_twJacquet_le_one_iff
-- name    : GlobalTheory.CompanionTheory.TwistedDual.rank_twJacquet_le_one_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:15.129183+00:00
-- url     : https://prove2.me/theorems/a7f4aec7-9597-5c2d-add5-8409d0e9a294
-- title:
--   Twisted Dual: rank tw Jacquet le one iff
-- statement:
--   The Twisted Dual construction uses the rank tw Jacquet le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EquivariantFunctionalsEqDualAnnihilator.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EquivariantFunctionalsEqDualAnnihilator.lean#L48-L54

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistedDual
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.TwistedDual.rank_twJacquet_le_one_iff (ρ : Representation ℂ G V) (N : Subgroup G) (θ : N →* ℂˣ) :
    Module.rank ℂ (TwJacquet ρ N θ) ≤ 1 ↔
      Module.rank ℂ (GroundTheory.Automorphic.Whittaker.equivariantFunctionals ρ
        (fun u : N => ((θ u : ℂˣ) : ℂ))) ≤ 1 := by sorry
