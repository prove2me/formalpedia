-- Prove2me | Theorems.hex_c4.hex_ef.Thm_GlobalTheory_CompanionTheory_BZMir_unipRad_two_le_derUnip
-- name    : GlobalTheory.CompanionTheory.BZMir.unipRad_two_le_derUnip
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:32:14.517028+00:00
-- url     : https://prove2.me/theorems/c4efd80f-ed7d-5f4b-a920-2cb5bc812c08
-- title:
--   BZMir: unip Rad two le der Unip
-- statement:
--   The BZMir construction uses the unip Rad two le der Unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalTwistedKernelTop.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalTwistedKernelTop.lean#L40-L55

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_48.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMir
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZMir.unipRad_two_le_derUnip {n N : ℕ} (h : ∑ c, ![n, N - n] c = N) :
    unipRad k (stdBlocks ![n, N - n] h) ≤ derUnip k N n := by sorry
