-- Prove2me | Theorems.hex_94.hex_d8.Thm_GlobalTheory_CompanionTheory_KFin_RankOne_span_comp_false
-- name    : GlobalTheory.CompanionTheory.KFin.RankOne.span_comp_false
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:33:21.141595+00:00
-- url     : https://prove2.me/theorems/94d88f5b-2f6a-579d-b370-c2de279756c9
-- title:
--   Rank One: span comp false
-- statement:
--   The Rank One construction uses the span comp false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeRankOneSplit.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeRankOneSplit.lean#L34-L52

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_fe.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeRankOneSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.RankOne
variable {k R V : Type} [Field k] [CommRing R] [AddCommGroup V] [Module R V]

theorem GlobalTheory.CompanionTheory.KFin.RankOne.span_comp_false (p : R →+* k) {c : R →+* R} {h : V → V → R} (hh : IsHerm c h) (w : V)
    (hu : IsUnit (h w w)) (𝔬 : Subring R) (L : Submodule 𝔬 V)
    (hspan : Submodule.span R (L : Set V) = ⊤) (hL : ∀ x ∈ L, ∃ r : R, x = r • w ∧ p r = 0) : False := by sorry
