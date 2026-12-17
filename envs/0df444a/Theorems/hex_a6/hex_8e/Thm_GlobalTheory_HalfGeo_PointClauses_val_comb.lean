-- Prove2me | Theorems.hex_a6.hex_8e.Thm_GlobalTheory_HalfGeo_PointClauses_val_comb
-- name    : GlobalTheory.HalfGeo.PointClauses.val_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:20.683781+00:00
-- url     : https://prove2.me/theorems/a68ecdb2-cddd-5e62-8344-4b3f6026a56e
-- title:
--   Point Clauses: val comb
-- statement:
--   The Point Clauses construction uses the val comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L43-L52

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_6e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCount
import Definitions.hex_3a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFull
import Theorems.hex_21.hex_d9.Thm_GlobalTheory_Adelic_LinSys_val_comb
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo GlobalTheory.HalfGeo.PointClauses
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HalfGeo.PointClauses.val_comb {p : ℕ} [Fact p.Prime] {N g : ℕ} (n : Fin N → ℕ) (h : Fin N → Fin g → ↥(intO ℂ_[p])) (b : Fin g → ℂ_[p]) :
    ∑ i, ((∑ m, (n m : ↥(intO ℂ_[p])) * h m i : ↥(intO ℂ_[p])) : ℂ_[p]) * b i =
      ∑ m, (n m : ℂ_[p]) * ∑ i, (h m i : ℂ_[p]) * b i := by sorry
