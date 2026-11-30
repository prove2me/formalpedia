-- Prove2me | Theorems.hex_88.hex_49.Thm_GlobalTheory_CompanionTheory_LeibPhiTw_det_unip
-- name    : GlobalTheory.CompanionTheory.LeibPhiTw.det_unip
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:33:20.393129+00:00
-- url     : https://prove2.me/theorems/8849dcd4-88bb-5116-bc18-50ed4a1a29ec
-- title:
--   Leib Phi Tw: det unip
-- statement:
--   The Leib Phi Tw construction uses the det unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeFunctorTwistEquiv.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeFunctorTwistEquiv.lean#L31-L44

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_3e.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhiTw
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.LeibPhiTw.det_unip (n : ℕ) (v : Multiplicative (Fin n → k)) :
    ((unip k n v : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k).det = 1 := by sorry
