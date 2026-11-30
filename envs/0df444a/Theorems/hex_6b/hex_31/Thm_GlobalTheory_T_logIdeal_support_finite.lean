-- Prove2me | Theorems.hex_6b.hex_31.Thm_GlobalTheory_T_logIdeal_support_finite
-- name    : GlobalTheory.T.logIdeal_support_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:30:46.758198+00:00
-- url     : https://prove2.me/theorems/6b311232-1c5a-4a9b-849e-f79ec1b3237b
-- title:
--   T: log Ideal support finite
-- statement:
--   The T construction uses the log Ideal support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogIdealSupportFiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogIdealSupportFiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFinite
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Theorems.hex_e3.hex_d0.Thm_PositivityTheory_Xgf_logIdeal_support_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.logIdeal_support_finite : ∀ (E : Type) [Field E] [NumberField E] (I : Ideal (𝓞 E)), I ≠ ⊥ → {p : Nat.Primes | ∃ j : 𝓞 E →+* ℂ_[p], logIdeal j I ≠ 0}.Finite := by sorry
