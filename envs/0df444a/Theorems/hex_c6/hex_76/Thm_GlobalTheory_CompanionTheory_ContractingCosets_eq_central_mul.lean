-- Prove2me | Theorems.hex_c6.hex_76.Thm_GlobalTheory_CompanionTheory_ContractingCosets_eq_central_mul
-- name    : GlobalTheory.CompanionTheory.ContractingCosets.eq_central_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:32:49.957417+00:00
-- url     : https://prove2.me/theorems/c676ebe8-0ad9-5f05-8c60-813a5a8b1407
-- title:
--   Contracting Cosets: eq central mul
-- statement:
--   The Contracting Cosets construction uses the eq central mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetMeasurable.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetMeasurable.lean#L26-L32

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_61.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideSide
import Definitions.hex_68.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContractingCosets
open ValuativeRel Matrix GroundTheory.Automorphic.GLnLocal

theorem GlobalTheory.CompanionTheory.ContractingCosets.eq_central_mul {G : Type*} [Group G] {x y x' y' A B : G}
    (hz : (x * A * y)⁻¹ * (x' * B * y') ∈ Subgroup.center G) :
    B = ((x * A * y)⁻¹ * (x' * B * y')) * ((x'⁻¹ * x) * A * (y * y'⁻¹)) := by sorry
