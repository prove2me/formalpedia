-- Prove2me | Theorems.hex_bb.hex_f1.Thm_GlobalTheory_FlatClosed_sym_del
-- name    : GlobalTheory.FlatClosed.sym_del
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:23.330485+00:00
-- url     : https://prove2.me/theorems/bbf1aa50-7a4c-5f1d-8a32-4875640a5574
-- title:
--   Flat Closed: sym del
-- statement:
--   The Flat Closed construction uses the sym del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L90-L93

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl riem)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (hermMat eval₂ bas IsType Alt delAt dbarAt dz dzb coefwise)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatClosed
variable {n : ℕ}
open Complex
variable {E : Type} [AddCommGroup E] [Module ℂ E] (D : E → E → E → ℝ)
  (hc : ∀ w x y, D w x y + D x y w + D y w x = 0) (ha : ∀ w x y, D w x y = -D w y x)
  (hJ : ∀ w x y, D w (I • x) (I • y) = D w x y) (hK : ∀ w x y, D w (I • x) y = -D w x (I • y))
include hc ha hJ hK

theorem GlobalTheory.FlatClosed.sym_del (a b c : E) : D c a b - D (I • c) (I • a) b = D a c b - D (I • a) (I • c) b ∧
    D c (I • a) b + D (I • c) a b = D a (I • c) b + D (I • a) c b := by sorry
