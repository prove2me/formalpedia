-- Prove2me | Theorems.hex_a1.hex_ee.Thm_GlobalTheory_FlagZ_WeightDrop_dim_closure_lt
-- name    : GlobalTheory.FlagZ.WeightDrop.dim_closure_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:45:38.60876+00:00
-- url     : https://prove2.me/theorems/a1eeb503-2542-5eb3-98a9-8f93cc49bccc
-- title:
--   Weight Drop: dim closure lt
-- statement:
--   The Weight Drop construction uses the dim closure lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricPullDetDual.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricPullDetDual.lean#L87-L92

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WeightDrop
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.FlagZ.WeightDrop.dim_closure_lt (x : ι × Fin (N + 1)) (h₀ : 0 < (x.2 : ℕ)) (h₁ : (x.2 : ℕ) < N) :
    topologicalKrullDim (closure ({forget x (genericPoint (Fl ι N))} : Set (FlOmit x))) < ((dimFl ι N + 1 : ℕ) : WithBot ℕ∞) := by sorry
