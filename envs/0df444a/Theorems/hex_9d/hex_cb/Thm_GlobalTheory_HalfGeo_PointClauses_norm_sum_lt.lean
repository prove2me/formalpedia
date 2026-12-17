-- Prove2me | Theorems.hex_9d.hex_cb.Thm_GlobalTheory_HalfGeo_PointClauses_norm_sum_lt
-- name    : GlobalTheory.HalfGeo.PointClauses.norm_sum_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:18:26.276586+00:00
-- url     : https://prove2.me/theorems/9dcbd388-7659-587d-8358-95bbb16e5e9f
-- title:
--   Point Clauses: norm sum lt
-- statement:
--   The Point Clauses construction uses the norm sum lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L20-L28

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_6e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCount
import Definitions.hex_3a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFull
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6c.hex_be.Thm_GlobalTheory_ZH_TestSpan_norm_sum_lt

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo GlobalTheory.HalfGeo.PointClauses
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HalfGeo.PointClauses.norm_sum_lt {K I : Type} [NormedField K] [IsUltrametricDist K] (s : Finset I) (f : I → K) {ν : ℝ} (hν : 0 < ν)
    (hf : ∀ i ∈ s, ‖f i‖ < ν) : ‖∑ i ∈ s, f i‖ < ν := by sorry
