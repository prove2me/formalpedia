-- Prove2me | Theorems.hex_8c.hex_e3.Thm_GlobalTheory_CompanionTheory_JacquetLemma_rep_injective
-- name    : GlobalTheory.CompanionTheory.JacquetLemma.rep_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:21:05.233134+00:00
-- url     : https://prove2.me/theorems/8ce36c03-cd72-55a8-8087-7bb2d15b5a48
-- title:
--   Jacquet Lemma: rep injective
-- statement:
--   The Jacquet Lemma construction uses the rep injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetFixedVectorLift.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetFixedVectorLift.lean#L66-L70

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_e1.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeCompatHoldsStatement
import Definitions.hex_fc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjectionStatement
import Definitions.hex_8d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusTrivialOnLeviCompactStatement
import Definitions.hex_2d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetReps
import Definitions.hex_9e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeConditionHoldsStatement
import Definitions.hex_cb.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExistsStatement
import Definitions.hex_37.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFixedLift
import Definitions.hex_c3.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VecStab
import Definitions.hex_ca.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedVectorLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetLemma

theorem GlobalTheory.CompanionTheory.JacquetLemma.rep_injective {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : G) : Function.Injective (ρ g) := by sorry
