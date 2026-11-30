-- Prove2me | Theorems.hex_84.hex_28.Thm_GlobalTheory_CompanionTheory_StdGoodAd_map_mem_unitary_of_ringEquiv
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.map_mem_unitary_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:11.575084+00:00
-- url     : https://prove2.me/theorems/8428c6ac-8b17-534f-8c1e-7c87da6b861a
-- title:
--   Std Good Ad: map mem unitary of ring Equiv
-- statement:
--   The Std Good Ad construction uses the map mem unitary of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L41-L50

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable {E 𝕜 : Type*} [NormedField E] [RCLike 𝕜] {n : ℕ}

theorem GlobalTheory.CompanionTheory.StdGoodAd.map_mem_unitary_of_ringEquiv (φ : E ≃+* 𝕜) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
    (k : Matrix (Fin n) (Fin n) E) (hk : ∀ y : Fin n → E, euclidNorm (y ᵥ* k) = euclidNorm y) :
    k.map φ ∈ unitaryGroup (Fin n) 𝕜 := by sorry
