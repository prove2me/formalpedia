-- Prove2me | Theorems.hex_7a.hex_7b.Thm_GlobalTheory_CompanionTheory_MatchLinear_avg_lin
-- name    : GlobalTheory.CompanionTheory.MatchLinear.avg_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:48:12.826334+00:00
-- url     : https://prove2.me/theorems/7a7b10a7-907b-5c59-86ec-a7e0e9442c76
-- title:
--   Match Linear: avg lin
-- statement:
--   The Match Linear construction uses the avg lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AvgEqZeroOfInfiniteRange.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AvgEqZeroOfInfiniteRange.lean#L33-L44

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_65.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOrbitConjCompactModCentralizerUnitary
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_f3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgEqZeroOfInfiniteRange
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchLinear

theorem GlobalTheory.CompanionTheory.MatchLinear.avg_lin {H : Type} [Group H] (S : Subgroup H) (hS : S.index ≠ 0) {J : Type} [Fintype J] (a : J → ℂ)
    (u : J → H → ℂ) (hu : ∀ j, S ≤ rStab (u j)) :
    avg (fun h => ∑ j, a j * u j h) = ∑ j, a j * avg (u j) := by sorry
