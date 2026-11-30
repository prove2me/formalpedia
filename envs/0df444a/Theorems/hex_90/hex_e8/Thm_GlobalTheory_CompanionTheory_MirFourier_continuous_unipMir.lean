-- Prove2me | Theorems.hex_90.hex_e8.Thm_GlobalTheory_CompanionTheory_MirFourier_continuous_unipMir
-- name    : GlobalTheory.CompanionTheory.MirFourier.continuous_unipMir
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:50:48.096009+00:00
-- url     : https://prove2.me/theorems/90e8dd6c-bb30-58a2-8a0c-4e89aa23cae9
-- title:
--   Mir Fourier: continuous unip Mir
-- statement:
--   The Mir Fourier construction uses the continuous unip Mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicRestrictionUnipotentSmooth.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicRestrictionUnipotentSmooth.lean#L25-L30

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_80.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicRestrictionUnipotentSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.MirFourier.continuous_unipMir (n : ℕ) : Continuous (unipMir k n) := by sorry
