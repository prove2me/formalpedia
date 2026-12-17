-- Prove2me | Theorems.hex_a0.hex_f8.Thm_MetricConjugation_GlobalTheory_CompanionTheory_MetConj_pn_eq_of_generatesAt
-- name    : MetricConjugation.GlobalTheory.CompanionTheory.MetConj.pn_eq_of_generatesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:57.168499+00:00
-- url     : https://prove2.me/theorems/a0f8e732-c6de-59d4-8580-d33a8cd06cb0
-- title:
--   Met Conj: pn eq of generates At
-- statement:
--   The Met Conj construction uses the pn eq of generates At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsConjOfConjNorms.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsConjOfConjNorms.lean#L16-L24

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEq
import Definitions.hex_b1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsConjOfConjNorms
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MetricConjugation
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option autoImplicit false
noncomputable section
open MetricConjugation.GlobalTheory MetricConjugation.GlobalTheory.CompanionTheory MetricConjugation.GlobalTheory.CompanionTheory.MetConj

theorem MetricConjugation.GlobalTheory.CompanionTheory.MetConj.pn_eq_of_generatesAt {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {σ : F →+* ℂ} {Δ : Y.Dv}
    {f : Y.Fn} {y : Pts Y σ} (hf : Δ.GeneratesAt (under y) f) (m : C.Met Y σ Δ) :
    C.pn Y σ Δ m (C.cx Y σ f) y =
      ‖ratVal (f * (eqn Δ (under y) : Y.Fn)) y‖ ^ 2 * C.pn Y σ Δ m (C.cx Y σ (genAt Δ (under y))) y := by sorry
