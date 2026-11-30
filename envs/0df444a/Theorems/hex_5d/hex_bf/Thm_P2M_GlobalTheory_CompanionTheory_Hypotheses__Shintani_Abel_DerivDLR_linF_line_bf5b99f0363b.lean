-- Prove2me | Theorems.hex_5d.hex_bf.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_linF_line_bf5b99f0363b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_linF_line_bf5b99f0363b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:27.650488+00:00
-- url     : https://prove2.me/theorems/5dbf3d30-8de9-55fd-8f10-c289ed565fbd
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR lin F line bf5b99f0363b: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR lin F line bf5b99f0363b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR lin F line bf5b99f0363b construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR lin F line bf5b99f0363b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L16-L25

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_b4.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesRealDerivativeFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DerivDLR
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_linF_line_bf5b99f0363b (a : ι → Fin r → ℝ) (b : ι → ℝ) (j : ι) (x : Fin r → ℝ) (i : Fin r) (t : ℝ) :
    linF a b j (x + t • (Pi.single i 1 : Fin r → ℝ)) = linF a b j x + t * a j i := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DerivDLR».«linF_line» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_linF_line_bf5b99f0363b
