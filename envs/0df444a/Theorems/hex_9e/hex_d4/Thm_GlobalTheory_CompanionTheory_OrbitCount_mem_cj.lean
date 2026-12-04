-- Prove2me | Theorems.hex_9e.hex_d4.Thm_GlobalTheory_CompanionTheory_OrbitCount_mem_cj
-- name    : GlobalTheory.CompanionTheory.OrbitCount.mem_cj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:44:13.942489+00:00
-- url     : https://prove2.me/theorems/9ed4f2dd-017b-59c7-8a18-ebb8df095d0a
-- title:
--   Orbit Count: mem cj
-- statement:
--   The Orbit Count construction uses the mem cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L91-L100

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]

theorem GlobalTheory.CompanionTheory.OrbitCount.mem_cj {G : Type} [Group G] {L : Subgroup G} {x g : G} :
    g ∈ cj L x ↔ x⁻¹ * g * x ∈ L := by sorry
