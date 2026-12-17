-- Prove2me | Theorems.hex_51.hex_4c.Thm_GlobalTheory_FlatModel_Proj_proj_eig
-- name    : GlobalTheory.FlatModel.Proj.proj_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:18:55.341382+00:00
-- url     : https://prove2.me/theorems/514c9564-d43f-59c7-a5e4-b468976b19ed
-- title:
--   Proj: proj eig
-- statement:
--   The Proj construction uses the proj eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectionStatementHolds.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectionStatementHolds.lean#L74-L76

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_35.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFrameValuationBound
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionStatementHolds
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LineNorm
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.Proj
variable {O S M κ : Type} [CommRing O] [CommRing S] [AddCommGroup M] [Module S M] [Fintype κ]
  (ρ : O →+* Module.End S M) (σ : O →+* S) (b : Module.Basis κ ℤ O) (c : κ → O)

theorem GlobalTheory.FlatModel.Proj.proj_eig {d : ℤ} (hc : ∑ i, c i * b i = (d : O)) (v : M) (hv : ∀ a, ρ a v = σ a • v) :
    ∑ i, σ (c i) • ρ (b i) v = (d : S) • v := by sorry
