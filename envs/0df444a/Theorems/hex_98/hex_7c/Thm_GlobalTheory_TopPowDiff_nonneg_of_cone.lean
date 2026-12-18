-- Prove2me | Theorems.hex_98.hex_7c.Thm_GlobalTheory_TopPowDiff_nonneg_of_cone
-- name    : GlobalTheory.TopPowDiff.nonneg_of_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:54:42.014122+00:00
-- url     : https://prove2.me/theorems/987c1f27-5235-59fc-8f2c-18ecf27cecc5
-- title:
--   Top Pow Diff: nonneg of cone
-- statement:
--   The Top Pow Diff construction uses the nonneg of cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormDifferenceBound.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormDifferenceBound.lean#L60-L68

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_3e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBound
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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

theorem GlobalTheory.TopPowDiff.nonneg_of_cone {D : ℕ} (num : GlobalTheory.VertForm.Form E D) (G : Set E)
    (F : MultilinearMap ℝ (fun _ : Fin D => E) ℝ)
    (hrad : ∀ N N' : Fin D → E, (∀ j, N j - N' j ∈ GlobalTheory.VertForm.rad num) → F N = F N')
    (hF : ∀ N : Fin D → E, (∀ j, N j ∈ G) → 0 ≤ F N) :
    ∀ N : Fin D → E, (∀ j, N j ∈ GlobalTheory.VertForm.cone num G) → 0 ≤ F N := by sorry
