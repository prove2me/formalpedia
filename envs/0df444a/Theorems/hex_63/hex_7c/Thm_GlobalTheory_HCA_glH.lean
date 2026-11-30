-- Prove2me | Theorems.hex_63.hex_7c.Thm_GlobalTheory_HCA_glH
-- name    : GlobalTheory.HCA.glH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:27:39.490934+00:00
-- url     : https://prove2.me/theorems/637c5155-5e6a-40cb-8dbd-40416e620553
-- title:
--   HCA: gl H
-- statement:
--   The HCA construction uses the gl H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GlRes.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GlRes.lean#L20-L20

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_f9.hex_85.Def_GroundTheory_AutomorphicForms_GKModules_RightRegular
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic
open GlobalTheory GlobalTheory.HCA
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable (E : Type) [Field E] [NumberField E] (a : ℕ)

theorem GlobalTheory.HCA.glH : IsExpLieAlgebra (glG E a) (glL E a) := by sorry
