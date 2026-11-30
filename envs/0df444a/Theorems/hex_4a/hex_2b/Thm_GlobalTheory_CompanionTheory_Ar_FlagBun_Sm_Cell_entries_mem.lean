-- Prove2me | Theorems.hex_4a.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_entries_mem
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.entries_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:28.417531+00:00
-- url     : https://prove2.me/theorems/4a2b6791-1465-47ec-8a53-21416ce7d181
-- title:
--   Cell: entries mem
-- statement:
--   The Cell construction uses the entries mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L183-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L183-L209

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.entries_mem {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] (Fd : IntermediateField Ω K) {r : ℕ}
    (T' : Matrix (Fin r) (Fin r) Ω) (hT : T'.det ≠ 0) (u C V : Matrix (Fin r) (Fin r) K)
    (hu0 : ∀ l k, l < k → u l k = 0) (hu1 : ∀ l, u l l = 1) (hC : ∀ l k, k < l → C l k = 0)
    (hV0 : ∀ l k, l < k → V l k = 0) (hV1 : ∀ l, V l l = 1)
    (h : T'.map (algebraMap Ω K) * u * C = V) (hF : ∀ l k, V l k ∈ Fd) (l k : Fin r) (hkl : k < l) :
    u l k ∈ Fd := by sorry
