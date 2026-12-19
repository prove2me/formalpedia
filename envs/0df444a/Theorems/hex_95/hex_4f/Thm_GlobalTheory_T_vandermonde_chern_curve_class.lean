-- Prove2me | Theorems.hex_95.hex_4f.Thm_GlobalTheory_T_vandermonde_chern_curve_class
-- name    : GlobalTheory.T.vandermonde_chern_curve_class
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:06:36.767085+00:00
-- url     : https://prove2.me/theorems/954f4f70-d1ee-55b2-b492-ab56ea388fe5
-- title:
--   T: vandermonde chern curve class
-- statement:
--   The T construction uses the vandermonde chern curve class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeChernCurveClassStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeChernCurveClassStatement.lean#L12-L13

import Mathlib
import Definitions.hex_01.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeChernCurveClass
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_90.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeChernCurveClassStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open GlobalTheory.CovTestDR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vandermonde_chern_curve_class : Hypotheses2 → HypothesesH → RegularAlteration → OnObj fun D O _ _ _ _ => ∀ R : ℝ, 2 ≤ R → O.Y.arDeg ∅ R ((∑ τ, (pSum τ 2 : Pol D.what₂.Tau O.Y.N)) * (lamA D.what₂.Tau O.Y.N O.Y.j ^ (dimGr D.what₂.Tau O.Y.N O.Y.j - 1) * (fibPt D.what₂.Tau O.Y.N O.Y.j - vdmCl D.what₂.Tau O.Y.N O.Y.j))) = O.Y.chern (invForm O.Y.j (fun _ => -(((O.Y.j : ℝ) - 1) / O.Y.j)) (fun _ => -(((O.Y.N : ℝ) - O.Y.j - 1) / ((O.Y.N : ℝ) - O.Y.j))) * curveCl D.what₂.Tau O.Y.N O.Y.j) := by sorry
