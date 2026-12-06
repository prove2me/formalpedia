-- Prove2me | Theorems.hex_72.hex_3a.Thm_GlobalTheory_GaussQuot_conn_gramQ
-- name    : GlobalTheory.GaussQuot.conn_gramQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:58:06.626945+00:00
-- url     : https://prove2.me/theorems/723afda3-e047-5cc8-82a5-5d1354eb7086
-- title:
--   Gauss Quot: conn gram Q
-- statement:
--   The Gauss Quot construction uses the conn gram Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleCurvatureFormula.lean#L49-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleCurvatureFormula.lean#L49-L72

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_50.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.GaussQuot
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.GaussQuot.conn_gramQ {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {x : V} (h1 : MContDiffAt 1 H x)
    (hh : (H x).IsHermitian) (hu : IsUnit (H x).det) (hs : IsUnit (subGram (H x)).det) (ξ : V) :
    conn (gramQ H) x ξ = quotMap m l * conn H x ξ * orthLift (H x) := by sorry
