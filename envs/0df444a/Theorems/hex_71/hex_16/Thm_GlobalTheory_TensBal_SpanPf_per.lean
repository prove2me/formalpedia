-- Prove2me | Theorems.hex_71.hex_16.Thm_GlobalTheory_TensBal_SpanPf_per
-- name    : GlobalTheory.TensBal.SpanPf.per
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:17:01.647386+00:00
-- url     : https://prove2.me/theorems/7116e127-7b9e-58b9-9f4a-cc927c371cea
-- title:
--   Span Pf: per
-- statement:
--   The Span Pf construction uses the per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiBalanceFormalSumMemSpanCubicalTheta.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiBalanceFormalSumMemSpanCubicalTheta.lean#L86-L90

import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_57.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumMemSpanCubicalTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensBal GlobalTheory.TensBal.SpanPf
variable {r : ℕ}

theorem GlobalTheory.TensBal.SpanPf.per (A A' : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) :
    ∑ a : Fin 6, rosatiε a • B r (rosVec A A' a i) (rosVec A A' a j) =
      B r (axv A i) (zv j) + B r (zv i) (axv A j) - B r (xv i) (azv A' j) - B r (azv A' i) (xv j) := by sorry
