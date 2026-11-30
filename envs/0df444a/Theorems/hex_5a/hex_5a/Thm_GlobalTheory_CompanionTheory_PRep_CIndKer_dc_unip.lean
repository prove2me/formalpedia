-- Prove2me | Theorems.hex_5a.hex_5a.Thm_GlobalTheory_CompanionTheory_PRep_CIndKer_dc_unip
-- name    : GlobalTheory.CompanionTheory.PRep.CIndKer.dc_unip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:27:01.449961+00:00
-- url     : https://prove2.me/theorems/5a5a4c8c-109f-5769-9e44-127d55f9f976
-- title:
--   CInd Ker: dc unip
-- statement:
--   The CInd Ker construction uses the dc unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L127-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L127-L138

import Mathlib
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_56.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PRep GlobalTheory.CompanionTheory.PRep.CIndKer
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.PRep.CIndKer.dc_unip (H U K : Subgroup G) [U.Normal] (hUH : U ≤ H) (c : G) :
    ∀ u ∈ U, ∀ g, g * u ∈ dc H K c ↔ g ∈ dc H K c := by sorry
