-- Prove2me | Theorems.hex_ce.hex_51.Thm_GlobalTheory_CompanionTheory_BZRes_OpenOrbit_vecMul_single_one
-- name    : GlobalTheory.CompanionTheory.BZRes.OpenOrbit.vecMul_single_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:41.594132+00:00
-- url     : https://prove2.me/theorems/ce51fdde-6abe-5465-b15d-808c4c262efd
-- title:
--   Open Orbit: vec Mul single one
-- statement:
--   The Open Orbit construction uses the vec Mul single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenDoubleCosetCriterion.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenDoubleCosetCriterion.lean#L30-L33

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_79.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes GlobalTheory.CompanionTheory.BZRes.OpenOrbit
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZRes.OpenOrbit.vecMul_single_one {N : ℕ} (M : Matrix (Fin N) (Fin N) k) (a : Fin N) :
    vecMul (Pi.single a 1) M = M a := by sorry
