-- Prove2me | Theorems.hex_5e.hex_2f.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_exists_polydisc
-- name    : GlobalTheory.CompanionTheory.PsiCondLoc.exists_polydisc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:24:45.555562+00:00
-- url     : https://prove2.me/theorems/5e2fbba7-4a68-599f-b8f2-5a64c6edc524
-- title:
--   Psi Cond Loc: exists polydisc
-- statement:
--   The Psi Cond Loc construction uses the exists polydisc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L62-L69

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
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PsiCondLoc.exists_polydisc {U : Set (Ainf F)} (hU : U ∈ 𝓝 (0 : Ainf F)) :
    ∃ δ > 0, ∀ x : Ainf F, (∀ w, ‖x w‖ < δ) → x ∈ U := by sorry
