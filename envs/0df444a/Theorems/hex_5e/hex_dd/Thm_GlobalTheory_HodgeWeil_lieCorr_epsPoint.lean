-- Prove2me | Theorems.hex_5e.hex_dd.Thm_GlobalTheory_HodgeWeil_lieCorr_epsPoint
-- name    : GlobalTheory.HodgeWeil.lieCorr_epsPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:25:56.200033+00:00
-- url     : https://prove2.me/theorems/5eddc0f3-7e55-593a-8bce-139866139abe
-- title:
--   Hodge Weil: lie Corr eps Point
-- statement:
--   The Hodge Weil construction uses the lie Corr eps Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamPolarizationFormPrimitive.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamPolarizationFormPrimitive.lean#L115-L124

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_2e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationFormPrimitive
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeWeil
variable {p : ℕ} {R : Type} [CommRing R] {A B : Over (Sp R)} [GrpObj A] [GrpObj B] {𝒜 ℬ : PDivGroup p R}

theorem GlobalTheory.HodgeWeil.lieCorr_epsPoint [Nontrivial R] (hR : (p : R) = 0) (u : ℬ.TorsionTower B) (b : CartierDual R (ℬ.A 1))
    (hb : cobOne R _ b = 0) {x : ℬ.Lie} (h : u.LieCorr x (spOver (epsPoint b hb) ≫ u.y 1)) (z : ℬ.omega)
    (a : ℬ.A 1) (ha : dUnit R a = z.1 1) : x z = b a := by sorry
