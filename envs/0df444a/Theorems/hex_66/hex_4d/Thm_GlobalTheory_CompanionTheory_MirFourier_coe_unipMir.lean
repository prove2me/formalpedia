-- Prove2me | Theorems.hex_66.hex_4d.Thm_GlobalTheory_CompanionTheory_MirFourier_coe_unipMir
-- name    : GlobalTheory.CompanionTheory.MirFourier.coe_unipMir
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:32:01.937131+00:00
-- url     : https://prove2.me/theorems/664d1a1d-7a58-5932-be50-065126a2cf23
-- title:
--   Mir Fourier: coe unip Mir
-- statement:
--   The Mir Fourier construction uses the coe unip Mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipMir.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipMir.lean#L46-L47

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_b8.hex_82.Def_GroundTheory_LocalFields_LocalFourierChar
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.MirFourier.coe_unipMir (n : ℕ) (x : Multiplicative (Fin n → k)) :
    ((unipMir k n x : Mir k n) : GL (Fin (n + 1)) k) = unip k n x := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.MirFourier.coe_unipMir
