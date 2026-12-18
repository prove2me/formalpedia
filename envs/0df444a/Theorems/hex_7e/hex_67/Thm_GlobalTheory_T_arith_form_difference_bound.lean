-- Prove2me | Theorems.hex_7e.hex_67.Thm_GlobalTheory_T_arith_form_difference_bound
-- name    : GlobalTheory.T.arith_form_difference_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:44:59.806574+00:00
-- url     : https://prove2.me/theorems/7e67b667-f328-54d7-9eeb-b3afef1ed734
-- title:
--   T: arith form difference bound
-- statement:
--   The T construction uses the arith form difference bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormDifferenceBoundStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormDifferenceBoundStatement.lean#L11-L12

import Mathlib
import Definitions.hex_3e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBound
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_20.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBoundStatement
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arith_form_difference_bound : ∀ (E : Type 1) [AddCommGroup E] [Module ℝ E] (D : ℕ) (num : Form E D), IsSymm num → ∀ (G : Set E) (o x y h : E) (b : ℝ), x ∈ cone num G → y + h ∈ cone num G → h ∈ cone num G → (∀ N : Fin D → E, (∀ j, N j ∈ G) → |num (Fin.cons (x - y) N)| ≤ b * num (Fin.cons o N)) → (∀ (v : Fin D → E) (j : Fin D), num (Fin.cons o (Function.update v j (x - y))) = 0) → |num (fun _ => x) - num (fun _ => y)| ≤ b * ∑ i : Fin (D + 1), num (Fin.cons o fun j : Fin D => if (j : ℕ) < i then y else y + (2 : ℝ) • h) := by sorry
