-- Prove2me | Theorems.hex_9b.hex_33.Thm_GlobalTheory_T_ramified_model_de_rham_of_height_alteration
-- name    : GlobalTheory.T.ramified_model_de_rham_of_height_alteration
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:29:20.386786+00:00
-- url     : https://prove2.me/theorems/9b3366fb-cd10-5e3e-8510-f6493629b1aa
-- title:
--   T: ramified model de rham of height alteration
-- statement:
--   The T construction uses the ramified model de rham of height alteration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedModelDeRhamOfHeightAlterationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedModelDeRhamOfHeightAlterationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedModelDeRhamOfHeightAlteration
import Definitions.hex_8d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelDR
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedModelDeRhamOfHeightAlterationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.CovTestDR GlobalTheory.EigWhole
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ramified_model_de_rham_of_height_alteration : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.RegularAlteration → GlobalTheory.EigWholeDR.RamModelDR := by sorry
