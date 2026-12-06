-- Prove2me | Theorems.hex_68.hex_54.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_exists_sub_mem_of_infinite
-- name    : GlobalTheory.CompanionTheory.PsiCondLoc.exists_sub_mem_of_infinite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:08:14.023995+00:00
-- url     : https://prove2.me/theorems/685430ed-ef60-5b2d-88d2-15af9f992146
-- title:
--   Psi Cond Loc: exists sub mem of infinite
-- statement:
--   The Psi Cond Loc construction uses the exists sub mem of infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L16-L42

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiCondLoc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain Filter Topology Metric
open Formalism.L2.SG.Pf.RescaleCore.NCov.AdCocptW

theorem GlobalTheory.CompanionTheory.PsiCondLoc.exists_sub_mem_of_infinite {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {C s : Set G} (hC : IsCompact C) (hs : s ⊆ C) (hi : s.Infinite) {V : Set G} (hV : V ∈ 𝓝 (0 : G)) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a - b ∈ V := by sorry
