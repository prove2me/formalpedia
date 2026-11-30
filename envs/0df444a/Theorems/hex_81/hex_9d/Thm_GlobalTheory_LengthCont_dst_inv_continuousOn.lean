-- Prove2me | Theorems.hex_81.hex_9d.Thm_GlobalTheory_LengthCont_dst_inv_continuousOn
-- name    : GlobalTheory.LengthCont.dst_inv_continuousOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:28:09.792157+00:00
-- url     : https://prove2.me/theorems/819d6fe7-2f01-5d4b-bafb-4d3c9c475085
-- title:
--   Length Cont: dst inv continuous On
-- statement:
--   The Length Cont construction uses the dst inv continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DstInvContinuousOn.lean#L72-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DstInvContinuousOn.lean#L72-L115

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_27.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DstInvContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LengthCont
variable {n ι : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.LengthCont.dst_inv_continuousOn [Nonempty n] (x : n → ℂ) (f : ι → n → ℂ) (s : Set ι) :
    ContinuousOn (fun g : Matrix n n ℂ => dst x f s g⁻¹) {g | IsUnit g.det} := by sorry
