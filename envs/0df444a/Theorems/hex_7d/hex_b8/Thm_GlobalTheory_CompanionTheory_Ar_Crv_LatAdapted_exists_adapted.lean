-- Prove2me | Theorems.hex_7d.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Crv_LatAdapted_exists_adapted
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.LatAdapted.exists_adapted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:22:37.14438+00:00
-- url     : https://prove2.me/theorems/7db86fff-9912-5a3a-8457-0d6df3b79819
-- title:
--   Lat Adapted: exists adapted
-- statement:
--   The Lat Adapted construction uses the exists adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeBasisAdaptedToSubspace.lean#L381-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeBasisAdaptedToSubspace.lean#L381-L391

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_9d.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBasisAdaptedToSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.LatAdapted
open GlobalTheory.CompanionTheory.Ar.Crv Module
variable {K : Type} [Field K] (C : ACurve K) (i : C.I)

theorem GlobalTheory.CompanionTheory.Ar.Crv.LatAdapted.exists_adapted (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V]
    (i : C.I) (n : ℕ) (b : Module.Basis (Fin n) K V) (L : AddSubgroup V) (W : Submodule K V)
    (h : IsLatOf C i b L) :
    ∃ (bW : Module.Basis (Fin (Module.finrank K W)) K W)
      (bQ : Module.Basis (Fin (Module.finrank K (V ⧸ W))) K (V ⧸ W))
      (b' : Module.Basis (Fin (Module.finrank K W + Module.finrank K (V ⧸ W))) K V),
      IsLatOf C i b' L ∧ IsLatOf C i bW (L.comap W.subtype.toAddMonoidHom) ∧
      IsLatOf C i bQ (L.map W.mkQ.toAddMonoidHom) ∧ (∀ j, b' (Fin.castAdd _ j) = bW j) ∧
      ∀ j, W.mkQ (b' (Fin.natAdd _ j)) = bQ j := by sorry
