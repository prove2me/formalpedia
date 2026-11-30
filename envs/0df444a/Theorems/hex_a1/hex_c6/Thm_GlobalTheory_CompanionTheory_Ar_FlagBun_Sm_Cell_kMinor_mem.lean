-- Prove2me | Theorems.hex_a1.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_kMinor_mem
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.kMinor_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:12.912638+00:00
-- url     : https://prove2.me/theorems/a1c6ab55-cf1a-43a3-99e2-4c9dc44b6090
-- title:
--   Cell: k Minor mem
-- statement:
--   The Cell construction uses the k Minor mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L168-L172

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.kMinor_mem {F : Type} [CommRing F] (D : Subring F) {n r : ℕ} (A : Matrix (Fin n) (Fin r) F)
    (hA : ∀ a b, A a b ∈ D) (k : ℕ) (hk : k ≤ r) (I : Fin k → Fin n) : kMinor A k hk I ∈ D := by sorry
