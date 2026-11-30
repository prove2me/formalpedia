-- Prove2me | Theorems.hex_ab.hex_e5.Thm_Formalism_MainNotions_J_tau_sum_bound_mono
-- name    : Formalism.MainNotions.J.tau_sum_bound_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:10:16.979205+00:00
-- url     : https://prove2.me/theorems/abe56a7f-daff-51d5-a677-da850576c4cb
-- title:
--   J: tau sum bound mono
-- statement:
--   The J construction uses the tau sum bound mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L74-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L74-L86

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.tau_sum_bound_mono {C C' bo : ℝ} (hC : C ≤ C') (h : Formalism.MainNotions.CornerGLContinuity.WeightSumBound D L C bo) : Formalism.MainNotions.CornerGLContinuity.WeightSumBound D L C' bo := by sorry
