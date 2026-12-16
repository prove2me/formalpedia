-- Prove2me | Theorems.hex_ac.hex_45.Thm_GlobalTheory_LKTrip_HTGroup_LocPBij_psiL_bijective
-- name    : GlobalTheory.LKTrip.HTGroup.LocPBij.psiL_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:59:36.306399+00:00
-- url     : https://prove2.me/theorems/ac45fed0-d8b7-5b64-81db-296bab8f3a1a
-- title:
--   Loc PBij: psi L bijective
-- statement:
--   The Loc PBij construction uses the psi L bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointsSimilitudeGLProductBijective.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointsSimilitudeGLProductBijective.lean#L57-L60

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
open GlobalTheory GlobalTheory.LKTrip GlobalTheory.LKTrip.HTGroup GlobalTheory.LKTrip.HTGroup.LocPBij
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.LKTrip.HTGroup.LocPBij.psiL_bijective : Function.Bijective (psiL G) := by sorry
