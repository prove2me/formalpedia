-- Prove2me | Theorems.hex_7d.hex_14.Thm_GlobalTheory_RootHtBound_abs_le_of_two
-- name    : GlobalTheory.RootHtBound.abs_le_of_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:43:28.311237+00:00
-- url     : https://prove2.me/theorems/7d142975-7008-5f3b-9828-911a07875b0c
-- title:
--   Root Ht Bound: abs le of two
-- statement:
--   The Root Ht Bound construction uses the abs le of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootHeightLeAbelianHeight.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootHeightLeAbelianHeight.lean#L30-L47

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightDualAndLinearCombStatement
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_d8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmplePullbackOfInducedHermitianBundleStatement
import Definitions.hex_6f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleSectionsAvoidClosedPointsStatement
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedBelowOffZeroLocusStatement
import Definitions.hex_7f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.ProjVar
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RootHtBound

theorem GlobalTheory.RootHtBound.abs_le_of_two (n₁ n₂ : ℕ) (c₁ c₂ K a r : ℝ) (hK : 0 ≤ K) (e₁ : -c₁ ≤ n₁ * (K * a) + r)
    (e₂ : -c₂ ≤ n₂ * (K * a) + -r) : |r| ≤ ((max n₁ n₂ : ℕ) * K + |c₁| + |c₂|) * (|a| + 1) := by sorry
