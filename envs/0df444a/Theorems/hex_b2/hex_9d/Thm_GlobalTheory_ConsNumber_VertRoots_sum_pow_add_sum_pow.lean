-- Prove2me | Theorems.hex_b2.hex_9d.Thm_GlobalTheory_ConsNumber_VertRoots_sum_pow_add_sum_pow
-- name    : GlobalTheory.ConsNumber.VertRoots.sum_pow_add_sum_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:58:08.700939+00:00
-- url     : https://prove2.me/theorems/b29d889b-a28d-5751-a81c-25ee10cbb484
-- title:
--   Vert Roots: sum pow add sum pow
-- statement:
--   The Vert Roots construction uses the sum pow add sum pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernEvaluationCollapseVertical.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernEvaluationCollapseVertical.lean#L16-L26

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernEvaluationCollapseVertical
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConsNumber GlobalTheory.ConsNumber.VertRoots

theorem GlobalTheory.ConsNumber.VertRoots.sum_pow_add_sum_pow {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] (k : ℕ)
    (a b : ι → R) (r : κ → R) (e : ι ≃ ι) (e' : ι ≃ κ)
    (ha : ∀ l, a l = r (e' l) ∨ a l = -r (e' l)) (hb : ∀ l, b l = -a (e l)) :
    (∑ l, a l ^ k) + ∑ l, b l ^ k = ∑ x, (r x ^ k + (-r x) ^ k) := by sorry
