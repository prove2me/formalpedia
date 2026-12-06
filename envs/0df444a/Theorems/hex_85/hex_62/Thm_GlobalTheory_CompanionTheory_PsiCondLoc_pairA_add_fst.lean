-- Prove2me | Theorems.hex_85.hex_62.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_pairA_add_fst
-- name    : GlobalTheory.CompanionTheory.PsiCondLoc.pairA_add_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:25:21.654554+00:00
-- url     : https://prove2.me/theorems/85620ef0-dc86-5496-8d65-f38ac6d6f55d
-- title:
--   Psi Cond Loc: pair A add fst
-- statement:
--   The Psi Cond Loc construction uses the pair A add fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L50-L52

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

theorem GlobalTheory.CompanionTheory.PsiCondLoc.pairA_add_fst (u w : Ainf F) : pairA F (u + w) 0 = pairA F u 0 + pairA F w 0 := by sorry
