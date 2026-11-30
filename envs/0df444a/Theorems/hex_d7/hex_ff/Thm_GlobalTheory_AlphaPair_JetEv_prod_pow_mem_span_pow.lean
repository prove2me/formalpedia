-- Prove2me | Theorems.hex_d7.hex_ff.Thm_GlobalTheory_AlphaPair_JetEv_prod_pow_mem_span_pow
-- name    : GlobalTheory.AlphaPair.JetEv.prod_pow_mem_span_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:56.202099+00:00
-- url     : https://prove2.me/theorems/d7ff4f7d-429f-50bd-b054-e5fe299a8246
-- title:
--   Jet Ev: prod pow mem span pow
-- statement:
--   The Jet Ev construction uses the prod pow mem span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/JetRingHomExistsUniqueSpec.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/JetRingHomExistsUniqueSpec.lean#L18-L21

import Mathlib
import Definitions.hex_9d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvBasicNEvalSubCoeffMem
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetRingHomExistsUniqueSpec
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.JetEv

theorem GlobalTheory.AlphaPair.JetEv.prod_pow_mem_span_pow {A κ : Type} [CommRing A] [Fintype κ] (a : κ → A) (e : κ → ℕ) :
    ∏ i, a i ^ e i ∈ Ideal.span (Set.range a) ^ (∑ i, e i) := by sorry
