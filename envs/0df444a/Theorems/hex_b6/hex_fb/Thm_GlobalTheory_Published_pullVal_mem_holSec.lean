-- Prove2me | Theorems.hex_b6.hex_fb.Thm_GlobalTheory_Published_pullVal_mem_holSec
-- name    : GlobalTheory.Published.pullVal_mem_holSec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:11:16.472649+00:00
-- url     : https://prove2.me/theorems/b6fb2088-c0d6-5f43-803c-75347d76352a
-- title:
--   Published: pull Val mem hol Sec
-- statement:
--   The Published construction uses the pull Val mem hol Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SerreHolomorphicSections.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SerreHolomorphicSections.lean#L43-L48

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_a5.hex_7d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SerreHolomorphicSections_4138b238f6add6c7
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.Published
variable {k k' : Type} [CommRing k] [CommRing k'] {Y Y' : Scheme.{0}} {p : Y ⟶ Sp k} {q : Y' ⟶ Sp k'}
  {r : Y' ⟶ Y} {σ : k →+* ℂ} {τ : k' →+* ℂ} {D D' : ℕ} {m : CxPts q τ → CxPts p σ} {B : LB Y}

theorem GlobalTheory.Published.pullVal_mem_holSec (hm : ∀ z, (m z).1 = z.1 ≫ r) {R : AnRead p σ D} (R' : AnRead q τ D')
    {s : B.ι → CxPts p σ → ℂ} (hs : s ∈ R.holSec B) : pullVal r m B s ∈ R'.holSec (B.pull r) := by sorry
