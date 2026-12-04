-- Prove2me | Theorems.hex_a1.hex_ab.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_two_sum
-- name    : GlobalTheory.CompanionTheory.CTFin.CapFactor.two_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:40:01.680152+00:00
-- url     : https://prove2.me/theorems/a1abc824-f239-5e8b-a307-49691c5abfb3
-- title:
--   Cap Factor: two sum
-- statement:
--   The Cap Factor construction uses the two sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliLeviFactorizationSum.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliLeviFactorizationSum.lean#L11-L11

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin GlobalTheory.SmGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapFactor

theorem GlobalTheory.CompanionTheory.CTFin.CapFactor.two_sum (n : Fin 2 → ℕ) : ∑ i, n i = n 0 + n 1 := by sorry
