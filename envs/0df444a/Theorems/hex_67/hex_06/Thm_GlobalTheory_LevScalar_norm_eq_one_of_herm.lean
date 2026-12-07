-- Prove2me | Theorems.hex_67.hex_06.Thm_GlobalTheory_LevScalar_norm_eq_one_of_herm
-- name    : GlobalTheory.LevScalar.norm_eq_one_of_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:22.391635+00:00
-- url     : https://prove2.me/theorems/670663b0-edc8-5d64-a053-a8354067da9f
-- title:
--   Lev Scalar: norm eq one of herm
-- statement:
--   The Lev Scalar construction uses the norm eq one of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverComparisonScalarEqOne.lean#L97-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverComparisonScalarEqOne.lean#L97-L120

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelComponentsDoubleCosetsCongruenceStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverComparisonScalarEqOne
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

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

theorem GlobalTheory.LevScalar.norm_eq_one_of_herm [IsCMField E] (hr : 0 < r) (G : Matrix (Fin r) (Fin r) E) (hG : G.det ≠ 0) (ζ : E)
    (h : ∀ v w, herm G (ζ • v) (ζ • w) = herm G v w) (φ : E →+* ℂ) : ‖φ ζ‖ = 1 := by sorry
