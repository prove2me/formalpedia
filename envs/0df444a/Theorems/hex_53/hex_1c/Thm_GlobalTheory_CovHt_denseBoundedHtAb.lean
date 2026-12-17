-- Prove2me | Theorems.hex_53.hex_1c.Thm_GlobalTheory_CovHt_denseBoundedHtAb
-- name    : GlobalTheory.CovHt.denseBoundedHtAb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:48:27.331538+00:00
-- url     : https://prove2.me/theorems/531c2f1b-1567-5856-a9b1-386a2f484626
-- title:
--   Cov Ht: dense Bounded Ht Ab
-- statement:
--   The Cov Ht construction uses the dense Bounded Ht Ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseClosedPointsBoundedHeight.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseClosedPointsBoundedHeight.lean#L15-L30

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFunctionsBoundClosePointsStatement
import Definitions.hex_ac.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensePointsRegularBoundedValuesStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseClosedPointsBoundedHeight
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.CovHt

theorem GlobalTheory.CovHt.denseBoundedHtAb : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ c : O.s.Comp,
    ∃ S : Set (O.var c).X, (∀ b ∈ S, IsClosed ({b} : Set (O.var c).X)) ∧ Dense S ∧
      ∃ C : ℝ, ∀ b ∈ S, (O.met.ab c).ht b ≤ C := by sorry
