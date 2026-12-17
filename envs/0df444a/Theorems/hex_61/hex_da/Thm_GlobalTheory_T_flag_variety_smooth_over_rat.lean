-- Prove2me | Theorems.hex_61.hex_da.Thm_GlobalTheory_T_flag_variety_smooth_over_rat
-- name    : GlobalTheory.T.flag_variety_smooth_over_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:10:30.194164+00:00
-- url     : https://prove2.me/theorems/61da0033-f9b5-5b61-9e95-4d705d47e42a
-- title:
--   T: flag variety smooth over rat
-- statement:
--   The T construction uses the flag variety smooth over rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietySmoothOverRatStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietySmoothOverRatStatement.lean#L10-L11

import Mathlib
import Definitions.hex_98.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietySmoothOverRat
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_87.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietySmoothOverRatStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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

theorem GlobalTheory.T.flag_variety_smooth_over_rat : ∀ (ι : Type) [Fintype ι] (N : ℕ), SmoothOfRelativeDimension (dimFl ι N) (pullback.snd (GlobalTheory.FlagZ.flStr ι N) (spMap (algebraMap ℤ ℚ))) := by sorry
