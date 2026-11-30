-- Prove2me | Theorems.hex_cc.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_kMinor_mul_upper
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.kMinor_mul_upper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:42:20.14773+00:00
-- url     : https://prove2.me/theorems/cc9a690e-e405-4cfb-9de4-7534c9fd2e3b
-- title:
--   Cell: k Minor mul upper
-- statement:
--   The Cell construction uses the k Minor mul upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L82-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L82-L101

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.kMinor_mul_upper {F : Type} [CommRing F] {n r : ℕ} (A : Matrix (Fin n) (Fin r) F)
    (C : Matrix (Fin r) (Fin r) F) (hC : ∀ l k, k < l → C l k = 0) (k : ℕ) (hk : k ≤ r) (I : Fin k → Fin n) :
    kMinor (A * C) k hk I = kMinor A k hk I * kMinor C k hk (Fin.castLE hk) := by sorry
