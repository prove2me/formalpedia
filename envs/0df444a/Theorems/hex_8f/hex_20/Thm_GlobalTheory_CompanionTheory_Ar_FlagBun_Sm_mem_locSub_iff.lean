-- Prove2me | Theorems.hex_8f.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_mem_locSub_iff
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.mem_locSub_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:33:16.795536+00:00
-- url     : https://prove2.me/theorems/8f200a3a-5d45-43dd-8f5b-3e91ae8063ba
-- title:
--   Sm: mem loc Sub iff
-- statement:
--   The Sm construction uses the mem loc Sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProdUpdateDiv.lean#L19-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProdUpdateDiv.lean#L19-L52

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
open AlgebraicGeometry CategoryTheory

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.mem_locSub_iff {F : Type} [Field F] {R : Subring F} {a : F} (ha : a ∈ R) (h0 : a ≠ 0) (b : F) :
    b ∈ locSub R a ↔ ∃ k : ℕ, a ^ k * b ∈ R := by sorry
