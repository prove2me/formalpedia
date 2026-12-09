-- Prove2me | Theorems.hex_48.hex_da.Thm_GlobalTheory_cuspForm_decay_step
-- name    : GlobalTheory.cuspForm_decay_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:47:51.763321+00:00
-- url     : https://prove2.me/theorems/48dabde4-ee07-5b10-8660-148488fa1513
-- title:
--   Global Theory: cusp Form decay step
-- statement:
--   The Global Theory construction uses the cusp Form decay step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormGLSiegelConeDecayOneStep.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormGLSiegelConeDecayOneStep.lean#L11-L26

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormNormLeOfUnipotentVariationStatement
import Definitions.hex_a2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalAdelicEqRatMulBoundedRealMulLeveStatement
import Definitions.hex_c5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeSmoothVariationAlongBoundedUnipotentStatement
import Definitions.hex_51.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGLSiegelConeDecayOneStep
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory

theorem GlobalTheory.cuspForm_decay_step : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ψ : Sm E a), IsCuspForm ψ → ∀ t : ℝ, 0 < t → ∀ i j : Fin a, (j : ℕ) = i + 1 → ∀ (Ω : Set (GL (Fin a) (Cinf E))), IsCompact Ω → ∃ (Ω' : Set (GL (Fin a) (Cinf E))) (B : Finset (Lie E a)) (C : ℝ), IsCompact Ω' ∧ 0 ≤ C ∧ ∀ (r : Fin a → ℝ) (d : GL (Fin a) (Cinf E)), (∀ i, 0 < r i) → (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) → d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) → ∀ M : ℝ, 0 ≤ M → (∀ Y ∈ B, ∀ c' ∈ Ω', ‖lieD Y ψ.1 (infGL E a (d * c'))‖ ≤ M) → ∀ c ∈ Ω, ‖ψ.1 (infGL E a (d * c))‖ ≤ C * (r j / r i) * M := by sorry
