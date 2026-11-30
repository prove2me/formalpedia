-- Prove2me | Theorems.hex_6c.hex_61.Thm_GlobalTheory_CompanionTheory_ContractingCosets_isOpen_doubleCoset
-- name    : GlobalTheory.CompanionTheory.ContractingCosets.isOpen_doubleCoset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:32:51.124549+00:00
-- url     : https://prove2.me/theorems/6c6197a1-222a-52c5-b8e0-438b553e239a
-- title:
--   Contracting Cosets: is Open double Coset
-- statement:
--   The Contracting Cosets construction uses the is Open double Coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetMeasurable.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetMeasurable.lean#L14-L24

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

theorem GlobalTheory.CompanionTheory.ContractingCosets.isOpen_doubleCoset {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (A : G) :
    IsOpen {g | ∃ x ∈ K, ∃ y ∈ K, g = x * A * y} := by sorry
