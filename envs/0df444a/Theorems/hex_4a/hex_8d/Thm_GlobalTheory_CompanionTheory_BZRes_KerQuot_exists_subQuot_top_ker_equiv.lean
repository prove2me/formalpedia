-- Prove2me | Theorems.hex_4a.hex_8d.Thm_GlobalTheory_CompanionTheory_BZRes_KerQuot_exists_subQuot_top_ker_equiv
-- name    : GlobalTheory.CompanionTheory.BZRes.KerQuot.exists_subQuot_top_ker_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:27.928789+00:00
-- url     : https://prove2.me/theorems/4a8de89f-ae0e-54e2-af52-5a96646852fa
-- title:
--   Ker Quot: exists sub Quot top ker equiv
-- statement:
--   The Ker Quot construction uses the exists sub Quot top ker equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveIntertwinerQuotientEquiv.lean#L7-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveIntertwinerQuotientEquiv.lean#L7-L31

import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_39.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes GlobalTheory.CompanionTheory.BZRes.KerQuot

theorem GlobalTheory.CompanionTheory.BZRes.KerQuot.exists_subQuot_top_ker_equiv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (R : ρ.IntertwiningMap τ) (hR : Function.Surjective R) :
    ∃ S : Subrepresentation ρ, S.toSubmodule = LinearMap.ker R.toLinearMap ∧
      Nonempty ((subQuot ⊤ S).Equiv τ) := by sorry
