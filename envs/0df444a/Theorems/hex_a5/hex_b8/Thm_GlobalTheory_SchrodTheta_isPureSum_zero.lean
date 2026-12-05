-- Prove2me | Theorems.hex_a5.hex_b8.Thm_GlobalTheory_SchrodTheta_isPureSum_zero
-- name    : GlobalTheory.SchrodTheta.isPureSum_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:49:33.713742+00:00
-- url     : https://prove2.me/theorems/a5b867d2-75e6-5679-8331-fdad59a76d67
-- title:
--   Schrod Theta: is Pure Sum zero
-- statement:
--   The Schrod Theta construction uses the is Pure Sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPureSumZero.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPureSumZero.lean#L24-L26

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_94.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraExtra
import Definitions.hex_72.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureSumZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.SchrodTheta
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SchrodTheta.isPureSum_zero {κ : Type} [Fintype κ] (vac : ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, (κ → Fv F v) → ℂ)
    (v₁ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (φ₀ : (κ → Fv F v₁) → ℂ) : IsPureSum vac v₁ φ₀ 0 := by sorry
