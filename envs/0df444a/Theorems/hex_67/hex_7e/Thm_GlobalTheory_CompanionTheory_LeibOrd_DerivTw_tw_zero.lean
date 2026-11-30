-- Prove2me | Theorems.hex_67.hex_7e.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_tw_zero
-- name    : GlobalTheory.CompanionTheory.LeibOrd.DerivTw.tw_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:43:08.989884+00:00
-- url     : https://prove2.me/theorems/677e74fb-129c-564e-8c6a-80dcca37ab93
-- title:
--   Deriv Tw: tw zero
-- statement:
--   The Deriv Tw construction uses the tw zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean#L120-L122

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.DerivTw
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LeibOrd.DerivTw.tw_zero {n : ℕ} (π : GRep k n) : GIso (π.tw 0) π := by sorry
