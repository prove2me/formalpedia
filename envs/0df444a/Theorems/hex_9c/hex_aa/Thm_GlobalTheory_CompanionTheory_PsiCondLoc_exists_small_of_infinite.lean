-- Prove2me | Theorems.hex_9c.hex_aa.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_exists_small_of_infinite
-- name    : GlobalTheory.CompanionTheory.PsiCondLoc.exists_small_of_infinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:25:08.257466+00:00
-- url     : https://prove2.me/theorems/9caaa773-0094-5fd0-9837-10e0833f83a5
-- title:
--   Psi Cond Loc: exists small of infinite
-- statement:
--   The Psi Cond Loc construction uses the exists small of infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L149-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L149-L196

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PsiCondLoc.exists_small_of_infinite (K : Submodule (𝓞 F) F) {α : 𝓞 F} (hα : α ≠ 0) (hαK : (α : F) ∈ K)
    {T : Set F} (hTK : T ⊆ K) (hT : T.Infinite)
    (hd : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ β : 𝓞 F, s - t ≠ (α : F) * (β : F))
    {V : Set (Ainf F)} (hV : V ∈ 𝓝 (0 : Ainf F)) :
    ∃ k ∈ K, k ≠ 0 ∧ algebraMap F (Ainf F) k ∈ V := by sorry
