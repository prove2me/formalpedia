-- Prove2me | Theorems.hex_c5.hex_9d.Thm_GlobalTheory_UPel_HT_rep_conj_of_trace_eq
-- name    : GlobalTheory.UPel.HT.rep_conj_of_trace_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:43:55.198496+00:00
-- url     : https://prove2.me/theorems/c59d61d2-055b-5cce-b931-cc9cc7a95689
-- title:
--   HT: rep conj of trace eq
-- statement:
--   The HT construction uses the rep conj of trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomConjOfTraceEqHarrisTaylorOrder.lean#L13-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomConjOfTraceEqHarrisTaylorOrder.lean#L13-L53

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_2c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOrderPiMatrixEmbeddingsStatement
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtendsAlgHomOfSpanOfFinrankEqStatement
import Definitions.hex_83.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationsEqualTracesConjugateStatement
import Definitions.hex_5f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomConjOfTraceEqHarrisTaylorOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT

theorem GlobalTheory.UPel.HT.rep_conj_of_trace_eq : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (g : ℕ) (ρ ρ' : D.O →+* Matrix (Fin g) (Fin g) ℂ), (∀ c : 𝓞 D.F, (ρ (algebraMap (𝓞 D.F) D.O c)).trace = (ρ' (algebraMap (𝓞 D.F) D.O c)).trace) → ∃ h : Matrix (Fin g) (Fin g) ℂ, IsUnit h ∧ ∀ a, ρ' a * h = h * ρ a := by sorry
