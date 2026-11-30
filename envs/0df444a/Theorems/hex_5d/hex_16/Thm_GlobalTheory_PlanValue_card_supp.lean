-- Prove2me | Theorems.hex_5d.hex_16.Thm_GlobalTheory_PlanValue_card_supp
-- name    : GlobalTheory.PlanValue.card_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:17:25.62416+00:00
-- url     : https://prove2.me/theorems/5d165ad8-d6e4-5ce9-9d78-ff1e495bff41
-- title:
--   Plan Value: card supp
-- statement:
--   The Plan Value construction uses the card supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeValueLePlanBlocks.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeValueLePlanBlocks.lean#L72-L81

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_c4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBoundStatement
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypings
import Definitions.hex_b0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.PlanValue
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]

theorem GlobalTheory.PlanValue.card_supp {l : ℕ} {W : ZMod d → ℕ} (p : Plan l d W) (N : ℕ) (h : ∀ a i, N ≤ i → p.y a i = 0) :
    (supp p).card ≤ d * (N - 1) := by sorry
