-- Prove2me | Theorems.hex_83.hex_7c.Thm_GlobalTheory_CompanionTheory_LeibPhi_Closed_row_levi
-- name    : GlobalTheory.CompanionTheory.LeibPhi.Closed.row_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:32:30.727495+00:00
-- url     : https://prove2.me/theorems/837c317c-ed80-5a33-8cbb-60ca6f7f5676
-- title:
--   Closed: row levi
-- statement:
--   The Closed construction uses the row levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedParabolicMulEmbeddedMirabolic.lean#L111-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedParabolicMulEmbeddedMirabolic.lean#L111-L125

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolic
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.LeibPhi.Closed
open GlobalTheory.CompanionTheory.BZPhiPhi
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.LeibPhi.Closed.row_levi (n : ℕ) (y : Mir k n) (t : Fin (n + 2)) :
    (((levi k (n + 1) (y : GL (Fin (n + 1)) k) : Mir k (n + 1)) : GL (Fin (n + 2)) k) :
        Matrix (Fin (n + 2)) (Fin (n + 2)) k) (Fin.castSucc (Fin.last n)) t =
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) k) (Fin.castSucc (Fin.last n)) t := by sorry
