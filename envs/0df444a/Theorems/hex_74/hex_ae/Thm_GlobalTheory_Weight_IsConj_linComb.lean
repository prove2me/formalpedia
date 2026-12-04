-- Prove2me | Theorems.hex_74.hex_ae.Thm_GlobalTheory_Weight_IsConj_linComb
-- name    : GlobalTheory.Weight.IsConj.linComb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:44:58.517585+00:00
-- url     : https://prove2.me/theorems/74aeb0d5-d43d-5a41-9ff0-1487955e0bc0
-- title:
--   Is Conj: lin Comb
-- statement:
--   The Is Conj construction uses the lin Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjFsBasisOfUnitary.lean#L160-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjFsBasisOfUnitary.lean#L160-L166

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open GlobalTheory
open CxPts
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ σ' : k →+* ℂ} {A B : LB Y}
open GlobalTheory.Weight
variable {φ : Weight p σ B} {φ' : Weight p σ' B}

theorem GlobalTheory.Weight.IsConj.linComb (h : φ.IsConj φ') {k' : Type} [CommRing k'] {Y' : Scheme.{0}}
    {q : Y' ⟶ Sp k'} {τ τ' : k' →+* ℂ} {κ : Type} [Fintype κ] (f : κ → (Y' ⟶ Y)) (ε : κ → ℤ)
    (m : κ → CxPts q τ → CxPts p σ) (hm : ∀ a z, (m a z).1 = z.1 ≫ f a)
    (m' : κ → CxPts q τ' → CxPts p σ') (hm' : ∀ a z, (m' a z).1 = z.1 ≫ f a) :
    (φ.linComb f ε m hm).IsConj (φ'.linComb f ε m' hm') := by sorry
