-- Prove2me | Theorems.hex_9b.hex_4a.Thm_GlobalTheory_LeviRed_levi_sum
-- name    : GlobalTheory.LeviRed.levi_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:57:26.903929+00:00
-- url     : https://prove2.me/theorems/9b4a9ab1-a630-58f4-afa9-b411e4582c65
-- title:
--   Levi Red: levi sum
-- statement:
--   The Levi Red construction uses the levi sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorRootExp.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorRootExp.lean#L51-L60

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_b4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundary
import Definitions.hex_65.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorRootExp
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviRed
open Filter Topology
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.LeviRed.levi_sum {α : Type} (s : Finset α) {F : α → (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) z) (w : ι → ℂ) :
    ReciprocityTheory.AnForm.levi (fun v => ∑ i ∈ s, F i v) z w = ∑ i ∈ s, ReciprocityTheory.AnForm.levi (F i) z w := by sorry
