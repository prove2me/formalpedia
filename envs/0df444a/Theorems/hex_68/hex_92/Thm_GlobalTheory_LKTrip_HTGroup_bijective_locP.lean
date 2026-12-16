-- Prove2me | Theorems.hex_68.hex_92.Thm_GlobalTheory_LKTrip_HTGroup_bijective_locP
-- name    : GlobalTheory.LKTrip.HTGroup.bijective_locP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:59:52.125483+00:00
-- url     : https://prove2.me/theorems/689290c6-8221-5470-b1a1-15fc559a12f3
-- title:
--   HTGroup: bijective loc P
-- statement:
--   The HTGroup construction uses the bijective loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointsSimilitudeGLProductBijective.lean#L64-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointsSimilitudeGLProductBijective.lean#L64-L118

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMapInjectivity
import Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivExtendingPadicAlgCl
import Definitions.hex_ba.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointsSimilitudeGLProductBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
open scoped TensorProduct
noncomputable section

theorem GlobalTheory.LKTrip.HTGroup.bijective_locP : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), Function.Bijective G.localization₂ := by sorry
