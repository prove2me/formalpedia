-- Prove2me | Theorems.hex_b2.hex_33.Thm_GlobalTheory_CompanionTheory_BZPsiPG_FibKer_continuous_midP
-- name    : GlobalTheory.CompanionTheory.BZPsiPG.FibKer.continuous_midP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:07.306285+00:00
-- url     : https://prove2.me/theorems/b233be53-ae49-5c9a-b41e-3c8daaf5c845
-- title:
--   Fib Ker: continuous mid P
-- statement:
--   The Fib Ker construction uses the continuous mid P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactCosetSet.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactCosetSet.lean#L31-L32

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
variable {k : Type}

theorem GlobalTheory.CompanionTheory.BZPsiPG.FibKer.continuous_midP [TopologicalSpace k] (i t : ℕ) : Continuous (middlePart (k := k) i t) := by sorry
