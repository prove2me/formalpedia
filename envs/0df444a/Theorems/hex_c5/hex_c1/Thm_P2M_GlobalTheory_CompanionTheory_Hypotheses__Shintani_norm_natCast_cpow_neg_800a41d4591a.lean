-- Prove2me | Theorems.hex_c5.hex_c1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_norm_natCast_cpow_neg_800a41d4591a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_norm_natCast_cpow_neg_800a41d4591a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:10.633385+00:00
-- url     : https://prove2.me/theorems/c5c17068-9a06-5660-aa8d-f99aa89bbb6c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani norm nat Cast cpow neg 800a41d4591a: P2 M Global Theory Companion Theory Hypotheses  Shintani norm nat Cast cpow neg 800a41d4591a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani norm nat Cast cpow neg 800a41d4591a construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani norm nat Cast cpow neg 800a41d4591a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaRayClassSummable.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaRayClassSummable.lean#L12-L21

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_02.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaRayClassSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_norm_natCast_cpow_neg_800a41d4591a (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«norm_natCast_cpow_neg» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_norm_natCast_cpow_neg_800a41d4591a
