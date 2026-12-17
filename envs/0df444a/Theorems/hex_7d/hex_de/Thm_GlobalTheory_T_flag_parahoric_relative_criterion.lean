-- Prove2me | Theorems.hex_7d.hex_de.Thm_GlobalTheory_T_flag_parahoric_relative_criterion
-- name    : GlobalTheory.T.flag_parahoric_relative_criterion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:12:33.35596+00:00
-- url     : https://prove2.me/theorems/7ddea2b0-059e-563e-9c91-9468e7b54319
-- title:
--   T: flag parahoric relative criterion
-- statement:
--   The T construction uses the flag parahoric relative criterion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagParahoricRelativeCriterionStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagParahoricRelativeCriterionStatement.lean#L10-L11

import Mathlib
import Definitions.hex_0a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterion
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_parahoric_relative_criterion : ∀ {ι : Type} {m k : ι → ℕ} {K : Type} [Field K] (O : Subring K) (A B A' : GlobalTheory.FlagBundle.Mat m K), GlobalTheory.FlagBundle.Par 0 O A → GlobalTheory.FlagBundle.Par k ⊤ (A * B⁻¹) → (GlobalTheory.FlagBundle.Par 0 O A' ∧ GlobalTheory.FlagBundle.Par k ⊤ (A' * B⁻¹) ↔ GlobalTheory.FlagBundle.Par k O (A' * A⁻¹)) := by sorry
