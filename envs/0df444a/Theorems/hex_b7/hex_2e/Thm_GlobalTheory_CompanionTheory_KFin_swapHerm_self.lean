-- Prove2me | Theorems.hex_b7.hex_2e.Thm_GlobalTheory_CompanionTheory_KFin_swapHerm_self
-- name    : GlobalTheory.CompanionTheory.KFin.swapHerm_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:33:13.010995+00:00
-- url     : https://prove2.me/theorems/b72ec9c3-45b2-5e38-b0d9-de45a06201ca
-- title:
--   KFin: swap Herm self
-- statement:
--   The KFin construction uses the swap Herm self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianSplitRankOne.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianSplitRankOne.lean#L35-L41

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_e1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianSplitRankOne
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {c : R →+* R} {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.swapHerm_self {e e' : R} (hee : e * e' = 0) (hce : c e = e') (hH : IsHerm c h) {a : V}
    (ha : e • a = a) : h a a = 0 := by sorry
