-- Prove2me | Theorems.hex_ca.hex_66.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_inv_one_add_sq_3f8ed43795d1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_inv_one_add_sq_3f8ed43795d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:50.746406+00:00
-- url     : https://prove2.me/theorems/ca6608f1-1042-575e-8dc9-419262b0f880
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable inv one add sq 3f8ed43795d1: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable inv one add sq 3f8ed43795d1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable inv one add sq 3f8ed43795d1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable inv one add sq 3f8ed43795d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummableInverseSquareProduct.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummableInverseSquareProduct.lean#L9-L14

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_de.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableInverseSquareProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_inv_one_add_sq_3f8ed43795d1 :
    Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«summable_inv_one_add_sq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_inv_one_add_sq_3f8ed43795d1
