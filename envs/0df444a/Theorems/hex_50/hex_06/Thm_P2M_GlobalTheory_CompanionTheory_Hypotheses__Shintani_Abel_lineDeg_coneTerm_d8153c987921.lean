-- Prove2me | Theorems.hex_50.hex_06.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_lineDeg_coneTerm_d8153c987921
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_lineDeg_coneTerm_d8153c987921
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:38.751627+00:00
-- url     : https://prove2.me/theorems/50067d2d-518a-536a-bab8-3d2fa33e1257
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel line Deg cone Term d8153c987921: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel line Deg cone Term d8153c987921
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel line Deg cone Term d8153c987921 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel line Deg cone Term d8153c987921 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeValuesNegativeIntegerRational.lean#L99-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeValuesNegativeIntegerRational.lean#L99-L126

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_d9.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeValuesNegativeIntegerRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_lineDeg_coneTerm_d8153c987921 (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ) (i : Fin r)
    (p : ℕ) : LineDeg i (Fintype.card ι * p + 1) (coneTerm a b (-(p : ℂ))) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«lineDeg_coneTerm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_lineDeg_coneTerm_d8153c987921
