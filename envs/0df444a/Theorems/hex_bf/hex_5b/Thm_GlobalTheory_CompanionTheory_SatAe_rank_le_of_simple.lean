-- Prove2me | Theorems.hex_bf.hex_5b.Thm_GlobalTheory_CompanionTheory_SatAe_rank_le_of_simple
-- name    : GlobalTheory.CompanionTheory.SatAe.rank_le_of_simple
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:56:53.381622+00:00
-- url     : https://prove2.me/theorems/bf5bdbe2-16da-59a3-bc12-3a435f1c1a83
-- title:
--   Sat Ae: rank le of simple
-- statement:
--   The Sat Ae construction uses the rank le of simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSatakeAlmostAll.lean#L56-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSatakeAlmostAll.lean#L56-L98

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_f4.hex_7c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCT
import Definitions.hex_15.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestTail
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.LFun.SatCompare GlobalTheory.LocGL GlobalTheory.WeylGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatAe

theorem GlobalTheory.CompanionTheory.SatAe.rank_le_of_simple {M ι : Type} [AddCommGroup M] [Module ℂ M] (S : Submodule ℂ M) (O : ι → Module.End ℂ M)
    (hne : S ≠ ⊥) (hirr : ∀ W ≤ S, (∀ i, ∀ x ∈ W, O i x ∈ W) → W = ⊥ ∨ W = S)
    (hc : ∀ x ∈ S, ∃ C : Set M, C.Countable ∧ C ⊆ S ∧ ∀ i, O i x ∈ Submodule.span ℂ C) :
    Module.rank ℂ S ≤ Cardinal.aleph0 := by sorry
