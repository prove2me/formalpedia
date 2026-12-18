-- Prove2me | Theorems.hex_8e.hex_bc.Thm_GlobalTheory_TopPowDiff_abs_le_on_cone
-- name    : GlobalTheory.TopPowDiff.abs_le_on_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:56:23.437114+00:00
-- url     : https://prove2.me/theorems/8ebc4fbe-8bc3-5ee0-9839-26fd09913790
-- title:
--   Top Pow Diff: abs le on cone
-- statement:
--   The Top Pow Diff construction uses the abs le on cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormDifferenceBound.lean#L70-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormDifferenceBound.lean#L70-L95

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_3e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBound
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopPowDiff
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

theorem GlobalTheory.TopPowDiff.abs_le_on_cone {D : ℕ} (num : GlobalTheory.VertForm.Form E D) (G : Set E) (a c : E) (b : ℝ)
    (hG : ∀ N : Fin D → E, (∀ j, N j ∈ G) → |num (Fin.cons a N)| ≤ b * num (Fin.cons c N)) :
    ∀ N : Fin D → E, (∀ j, N j ∈ GlobalTheory.VertForm.cone num G) →
      |num (Fin.cons a N)| ≤ b * num (Fin.cons c N) := by sorry
