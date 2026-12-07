-- Prove2me | Theorems.hex_b6.hex_c2.Thm_GlobalTheory_LevModel_moved_iff
-- name    : GlobalTheory.LevModel.moved_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:03:11.404987+00:00
-- url     : https://prove2.me/theorems/b6c2b1c5-81cf-5a23-b4aa-c3b40df279a5
-- title:
--   Lev Model: moved iff
-- statement:
--   The Lev Model construction uses the moved iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFramedLiftsEquivMovedGroupCosets.lean#L85-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFramedLiftsEquivMovedGroupCosets.lean#L85-L103

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticGroupConjIsometryMovesCoverPoint
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_a9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFramedLiftsEquivMovedGroupCosets
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
open GlobalTheory GlobalTheory.LevModel
open ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LevModel.moved_iff {Ψ₂ Ψ : Finset (E →+* ℂ)} (h : Ψ₂ = Ψ) (δ g : GL (Fin r) E) {x₂ x₂' : Frame Ψ₂ r} {x₁ x₁' : Frame Ψ r}
    (m : ∀ (τ : E →+* ℂ) (h₂ : τ ∈ Ψ₂) (h₁ : τ ∈ Ψ),
      mat x₁ ⟨τ, h₁⟩ = (δ : Matrix (Fin r) (Fin r) E).map τ * mat x₂ ⟨τ, h₂⟩)
    (m' : ∀ (τ : E →+* ℂ) (h₂ : τ ∈ Ψ₂) (h₁ : τ ∈ Ψ),
      mat x₁' ⟨τ, h₁⟩ = (δ : Matrix (Fin r) (Fin r) E).map τ * mat x₂' ⟨τ, h₂⟩) :
    (∃ b ∈ Bor Ψ₂ r, x₂' = rmul (lact g x₂) b) ↔ ∃ b ∈ Bor Ψ r, x₁' = rmul (lact (MulAut.conj δ g) x₁) b := by sorry
