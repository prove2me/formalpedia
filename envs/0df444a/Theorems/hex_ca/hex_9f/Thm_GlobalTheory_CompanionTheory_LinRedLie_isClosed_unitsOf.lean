-- Prove2me | Theorems.hex_ca.hex_9f.Thm_GlobalTheory_CompanionTheory_LinRedLie_isClosed_unitsOf
-- name    : GlobalTheory.CompanionTheory.LinRedLie.isClosed_unitsOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:04:31.195601+00:00
-- url     : https://prove2.me/theorems/ca9f23d8-4083-5299-bfe4-ac5a5bf870c6
-- title:
--   Lin Red Lie: is Closed units Of
-- statement:
--   The Lin Red Lie construction uses the is Closed units Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieAlgebraOfExpLocal.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieAlgebraOfExpLocal.lean#L21-L25

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_8f.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedMatrixGroupImage
import Definitions.hex_f1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieAlgebraOfExpLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedLie
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}

theorem GlobalTheory.CompanionTheory.LinRedLie.isClosed_unitsOf (hG : GlobalTheory.LinRed.IsLinRed G) :
    IsClosed (unitsOf hG : Set (Matrix (Fin n) (Fin n) ℂ)ˣ) := by sorry
