-- Prove2me | Theorems.hex_c2.hex_d0.Thm_GlobalTheory_LevScalar_det_ne_zero_of_gram
-- name    : GlobalTheory.LevScalar.det_ne_zero_of_gram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:44:15.124716+00:00
-- url     : https://prove2.me/theorems/c2d0b983-8763-5ad1-929c-be309317d838
-- title:
--   Lev Scalar: det ne zero of gram
-- statement:
--   The Lev Scalar construction uses the det ne zero of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverComparisonScalarEqOne.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverComparisonScalarEqOne.lean#L73-L81

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelComponentsDoubleCosetsCongruenceStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverComparisonScalarEqOne
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
open GlobalTheory GlobalTheory.LevScalar
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

theorem GlobalTheory.LevScalar.det_ne_zero_of_gram [IsCMField E] (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (hG : G.det ≠ 0)
    (u : Matrix (Fin r) (Fin r) ℂ) (hu : gram τ G u = G.map τ) : u.det ≠ 0 := by sorry
