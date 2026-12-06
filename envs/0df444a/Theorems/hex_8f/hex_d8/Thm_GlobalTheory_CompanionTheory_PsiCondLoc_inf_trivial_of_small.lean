-- Prove2me | Theorems.hex_8f.hex_d8.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_inf_trivial_of_small
-- name    : GlobalTheory.CompanionTheory.PsiCondLoc.inf_trivial_of_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:59.655922+00:00
-- url     : https://prove2.me/theorems/8fd890cf-e1e4-5da6-bfd7-3f6504b437c9
-- title:
--   Psi Cond Loc: inf trivial of small
-- statement:
--   The Psi Cond Loc construction uses the inf trivial of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L198-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L198-L244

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

theorem GlobalTheory.CompanionTheory.PsiCondLoc.inf_trivial_of_small {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) (K : Submodule (𝓞 F) F)
    (hK : ∀ x ∈ K, ψ (pairA F (algebraMap F (Ainf F) x) 0) = 1)
    (hs : ∀ V ∈ 𝓝 (0 : Ainf F), ∃ k ∈ K, k ≠ 0 ∧ algebraMap F (Ainf F) k ∈ V) (x : Ainf F) :
    ψ (pairA F x 0) = 1 := by sorry
