-- Prove2me | Theorems.hex_cb.hex_a9.Thm_GlobalTheory_HopfFn_cocomm
-- name    : GlobalTheory.HopfFn.cocomm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:52:31.073483+00:00
-- url     : https://prove2.me/theorems/cba912be-f947-52e3-ab11-09d219b5f3f5
-- title:
--   Hopf Fn: cocomm
-- statement:
--   The Hopf Fn construction uses the cocomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderHopfComultiplication.lean#L310-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderHopfComultiplication.lean#L310-L324

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_67.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderHopfComultiplication
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HopfFn
open Algebra.TensorProduct
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {M : Type} [CommGroup M] [Finite M] (O : Subalgebra R (M → K)) [Module.Flat R O]
  (hΔ : ∀ f ∈ O, ∃ T : O ⊗[R] O, ∀ a b : M, ev2 O a b T = f (a * b))
  (hε : ∀ f ∈ O, ∃ c : R, algebraMap R K c = f 1)
  (hS : ∀ f ∈ O, (fun a => f a⁻¹) ∈ O)

theorem GlobalTheory.HopfFn.cocomm : letI := bialg O hΔ hε; IsCocomm R O := by sorry
