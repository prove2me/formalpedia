-- Prove2me | Theorems.hex_a9.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_nat_mul_integer_593816430b38
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_nat_mul_integer_593816430b38
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:03.017835+00:00
-- url     : https://prove2.me/theorems/a97f5812-6b52-531b-af7d-c1d660e5ec82
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists nat mul integer 593816430b38: P2 M Global Theory Companion Theory Hypotheses  Shintani exists nat mul integer 593816430b38
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists nat mul integer 593816430b38 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists nat mul integer 593816430b38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L129-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L129-L140

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_nat_mul_integer_593816430b38 (x : F) : ∃ (D : ℕ) (z : 𝓞 F), 0 < D ∧ (z : F) = (D : F) * x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_nat_mul_integer» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_nat_mul_integer_593816430b38
