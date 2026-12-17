-- Prove2me | Theorems.hex_54.hex_98.Thm_GlobalTheory_ConstLat_CramerFrame_MaxFun_prod_div_succ
-- name    : GlobalTheory.ConstLat.CramerFrame.MaxFun.prod_div_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:21.140312+00:00
-- url     : https://prove2.me/theorems/54980d1e-f63d-548e-8f6c-7fc86e5ac002
-- title:
--   Max Fun: prod div succ
-- statement:
--   The Max Fun construction uses the prod div succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartRegularMinorNorms.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartRegularMinorNorms.lean#L71-L78

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Definitions.hex_45.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMatricesValueMultiplicative
import Definitions.hex_53.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionEquivRegularUnitValue
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularMinorNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame GlobalTheory.ConstLat.CramerFrame.MaxFun

theorem GlobalTheory.ConstLat.CramerFrame.MaxFun.prod_div_succ (ν : ℕ → ℝ) (h : ∀ i, ν i ≠ 0) (k : ℕ) : ∏ i : Fin k, ν i / ν ((i : ℕ) + 1) = ν 0 / ν k := by sorry
