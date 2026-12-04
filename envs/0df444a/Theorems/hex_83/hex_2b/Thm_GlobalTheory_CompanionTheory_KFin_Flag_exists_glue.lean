-- Prove2me | Theorems.hex_83.hex_2b.Thm_GlobalTheory_CompanionTheory_KFin_Flag_exists_glue
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.exists_glue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:27:49.759657+00:00
-- url     : https://prove2.me/theorems/832b6cdd-4596-55d7-9aca-bd9d73fd0971
-- title:
--   Flag: exists glue
-- statement:
--   The Flag construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L380-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L380-L421

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_5e.hex_5d.Thm_GlobalTheory_UnitaryGlue_exists_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.Flag.exists_glue (hR : IsHermRing c 𝔬) [Module.Finite R V] (H : IsHerm c h) (P : IsPerfect h) {x y x' y' : V}
    (hy : IsHyp h x y) (hy' : IsHyp h x' y') (ψ : perp H x y →ₗ[R] V)
    (hψ : ∀ a b, h (ψ a) (ψ b) = h a b) (hψ' : ∀ a, ψ a ∈ perp H x' y') :
    ∃ p : V ≃ₗ[R] V, (∀ a b, h (p a) (p b) = h a b) ∧ p x = x' ∧ p y = y' ∧
      ∀ a : perp H x y, p a = ψ a := by sorry
