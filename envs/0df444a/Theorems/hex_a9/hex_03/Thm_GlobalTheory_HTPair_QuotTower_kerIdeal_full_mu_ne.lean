-- Prove2me | Theorems.hex_a9.hex_03.Thm_GlobalTheory_HTPair_QuotTower_kerIdeal_full_mu_ne
-- name    : GlobalTheory.HTPair.QuotTower.kerIdeal_full_mu_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:00:07.526705+00:00
-- url     : https://prove2.me/theorems/a90315c2-9ddd-526d-8166-181a4e759c3f
-- title:
--   Quot Tower: ker Ideal full mu ne
-- statement:
--   The Quot Tower construction uses the ker Ideal full mu ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L117-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L117-L130

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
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
open Coalgebra
open GlobalTheory GlobalTheory.HTPair
open GlobalTheory.PDiv
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective

theorem GlobalTheory.HTPair.QuotTower.kerIdeal_full_mu_ne (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Nontrivial O] :
    kerIdeal ((QuotTower.full (PDivGroup.mu p O)).j 0) ≠ augIdeal O ((PDivGroup.mu p O).A 1) := by sorry
