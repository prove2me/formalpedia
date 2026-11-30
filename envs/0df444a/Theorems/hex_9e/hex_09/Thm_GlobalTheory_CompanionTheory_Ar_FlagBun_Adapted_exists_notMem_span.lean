-- Prove2me | Theorems.hex_9e.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_exists_notMem_span
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_notMem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:35:19.766242+00:00
-- url     : https://prove2.me/theorems/9e091867-d8d4-499a-8c78-6a85db2e2113
-- title:
--   Adapted: exists not Mem span
-- statement:
--   The Adapted construction uses the exists not Mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L106-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L106-L130

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_notMem_span {F M : Type} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    {r k : ℕ} (q : Fin r → M) (w : Fin (k + 1) → M) (hw : LinearIndependent F w) :
    ∃ l, w l ∉ Submodule.span F (q '' {a : Fin r | (a : ℕ) < k}) := by sorry
