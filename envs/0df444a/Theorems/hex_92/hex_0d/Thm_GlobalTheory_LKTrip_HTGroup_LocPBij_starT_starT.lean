-- Prove2me | Theorems.hex_92.hex_0d.Thm_GlobalTheory_LKTrip_HTGroup_LocPBij_starT_starT
-- name    : GlobalTheory.LKTrip.HTGroup.LocPBij.starT_starT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:56:49.947664+00:00
-- url     : https://prove2.me/theorems/920d0eda-ae94-5938-a445-729543cc43b9
-- title:
--   Loc PBij: star T star T
-- statement:
--   The Loc PBij construction uses the star T star T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointsSimilitudeGLProductBijective.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointsSimilitudeGLProductBijective.lean#L15-L20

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

theorem GlobalTheory.LKTrip.HTGroup.LocPBij.starT_starT (x : ℚ_[p] ⊗[ℚ] G.C) :
    (starT G.star ℚ_[p] (starT G.star ℚ_[p] x).unop).unop = x := by sorry
