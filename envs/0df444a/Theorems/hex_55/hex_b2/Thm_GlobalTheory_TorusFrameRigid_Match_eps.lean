-- Prove2me | Theorems.hex_55.hex_b2.Thm_GlobalTheory_TorusFrameRigid_Match_eps
-- name    : GlobalTheory.TorusFrameRigid.Match.eps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:14:52.744532+00:00
-- url     : https://prove2.me/theorems/55b2c42a-160d-5668-9961-44ad7301dce1
-- title:
--   Match: eps
-- statement:
--   The Match construction uses the eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ParOfTraceOne.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ParOfTraceOne.lean#L41-L46

import Mathlib
import Definitions.hex_fd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_TorusAtExists
import Definitions.hex_dc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_f0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsGeneratorsLattice
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ParOfTraceOne
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusFrameRigid
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable {Y Y' : PT E} {ψ : Vsp Y.dim ≃ₗ[ℝ] Vsp Y'.dim}
variable [IsCMField E] {r : ℕ} {X : Data E r} {x : Frame X.Ψ r}
open GlobalTheory.SemicharIndep
omit [IsCMField E]

theorem GlobalTheory.TorusFrameRigid.Match.eps (h : Match Y Y' ψ) {w : 𝓞 E} (he : EpsBy Y w) (he' : EpsBy Y' w) :
    ∀ y ∈ Y.L, Y'.eps (ψ y) = Y.eps y := by sorry
