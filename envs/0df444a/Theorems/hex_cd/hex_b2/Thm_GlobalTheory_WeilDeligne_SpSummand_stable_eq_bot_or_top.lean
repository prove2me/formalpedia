-- Prove2me | Theorems.hex_cd.hex_b2.Thm_GlobalTheory_WeilDeligne_SpSummand_stable_eq_bot_or_top
-- name    : GlobalTheory.WeilDeligne.SpSummand.stable_eq_bot_or_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:13:08.743163+00:00
-- url     : https://prove2.me/theorems/cdb2f7ba-8e6a-5b97-84e8-0b1fd88b7c35
-- title:
--   Sp Summand: stable eq bot or top
-- statement:
--   The Sp Summand construction uses the stable eq bot or top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemOfLpCharLpSpEqSumList.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemOfLpCharLpSpEqSumList.lean#L79-L84

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfIntertwining
import Definitions.hex_5c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemOfLpCharLpSpEqSumList
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SpSummand
open TensorProduct Module
variable {G V V' : Type} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.WeilDeligne.SpSummand.stable_eq_bot_or_top {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible) (S : Submodule ℂ V)
    (hS : ∀ g v, v ∈ S → ρ g v ∈ S) : S = ⊥ ∨ S = ⊤ := by sorry
