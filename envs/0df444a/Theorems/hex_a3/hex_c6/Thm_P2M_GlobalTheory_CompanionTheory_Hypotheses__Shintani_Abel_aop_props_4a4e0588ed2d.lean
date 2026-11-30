-- Prove2me | Theorems.hex_a3.hex_c6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_aop_props_4a4e0588ed2d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_aop_props_4a4e0588ed2d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:20:14.081092+00:00
-- url     : https://prove2.me/theorems/a3c637a2-27c5-5ea2-a60c-f545e456e6d5
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel aop props 4a4e0588ed2d: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel aop props 4a4e0588ed2d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel aop props 4a4e0588ed2d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel aop props 4a4e0588ed2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsBoundedGood.lean#L125-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsBoundedGood.lean#L125-L137

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_e0.hex_eb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurther
import Definitions.hex_2b.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationOperatorsBoundedGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open AopProps

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_aop_props_4a4e0588ed2d : ∀ (r l : ℕ) (i : Fin r) (v : (Fin r → ℕ) → ℚ), 0 < l → GoodAt l i v → BddW v →
    BddW (Aop l i v) ∧ BddW (Bop l i v) ∧ GoodAt l i (Aop l i v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«aop_props» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_aop_props_4a4e0588ed2d
