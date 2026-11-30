-- Prove2me | Theorems.hex_cb.hex_f8.Thm_GlobalTheory_CompanionTheory_LeibPhi_Closed_mirProj_levi_eq
-- name    : GlobalTheory.CompanionTheory.LeibPhi.Closed.mirProj_levi_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:45:23.818916+00:00
-- url     : https://prove2.me/theorems/cbf8432f-6a82-45f8-9bed-df399304d9eb
-- title:
--   Closed: mir Proj levi eq
-- statement:
--   The Closed construction uses the mir Proj levi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedParabolicMulEmbeddedMirabolic.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedParabolicMulEmbeddedMirabolic.lean#L79-L82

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

theorem GlobalTheory.CompanionTheory.LeibPhi.Closed.mirProj_levi_eq (n : ℕ) (A : GL (Fin n) k) : mirabolicProjection k n (levi k n A) = A := by sorry
