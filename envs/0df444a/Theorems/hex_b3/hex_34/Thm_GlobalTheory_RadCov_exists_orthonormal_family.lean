-- Prove2me | Theorems.hex_b3.hex_34.Thm_GlobalTheory_RadCov_exists_orthonormal_family
-- name    : GlobalTheory.RadCov.exists_orthonormal_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:36.562448+00:00
-- url     : https://prove2.me/theorems/b3345420-0f01-584f-b604-8ba06e966fbe
-- title:
--   Rad Cov: exists orthonormal family
-- statement:
--   The Rad Cov construction uses the exists orthonormal family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBlockFrameOfComplexFlag.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBlockFrameOfComplexFlag.lean#L24-L38

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_bb.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBlockFrameOfComplexFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.RadCov
open scoped InnerProductSpace

theorem GlobalTheory.RadCov.exists_orthonormal_family {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (P : Submodule ℂ E) {r : ℕ} (hr : Module.finrank ℂ P = r) :
    ∃ e : Fin r → E, Orthonormal ℂ e ∧ (∀ j, e j ∈ P) ∧
      ∀ y, (∀ j, ⟪e j, y⟫_ℂ = 0) → y ∈ Pᗮ := by sorry
