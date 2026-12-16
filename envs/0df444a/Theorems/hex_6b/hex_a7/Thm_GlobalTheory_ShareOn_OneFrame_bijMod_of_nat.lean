-- Prove2me | Theorems.hex_6b.hex_a7.Thm_GlobalTheory_ShareOn_OneFrame_bijMod_of_nat
-- name    : GlobalTheory.ShareOn.OneFrame.bijMod_of_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:33:19.766708+00:00
-- url     : https://prove2.me/theorems/6ba79fbb-3408-5cfd-b9ee-b9fb101df544
-- title:
--   One Frame: bij Mod of nat
-- statement:
--   The One Frame construction uses the bij Mod of nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTransporterMovesFrameReadsInverse.lean#L51-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTransporterMovesFrameReadsInverse.lean#L51-L71

import Mathlib
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspOfMovesAt
import Definitions.hex_63.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryTriangularPeriodsOfFramePointMove
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRationalIsometryOfTraceIsometry
import Definitions.hex_5f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotAntiIsometryOfTriangularRelatedPeriods
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesDifferByIsometryAndTriangularOfPeriods
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.OneFrame
variable {R : Type} [CommRing R] {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

theorem GlobalTheory.ShareOn.OneFrame.bijMod_of_nat {I : Ideal R} (f : M →ₗ[R] N) {n : ℕ} (hn : (n : R) ∈ I)
    (h₁ : ∀ a, (∃ b, f a = n • b) → ∃ b, a = n • b) (h₂ : ∀ b, ∃ a e, b = f a + n • e) : BijMod I f := by sorry
