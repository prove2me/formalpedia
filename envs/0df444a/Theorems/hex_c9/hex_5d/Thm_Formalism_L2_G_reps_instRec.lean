-- Prove2me | Theorems.hex_c9.hex_5d.Thm_Formalism_L2_G_reps_instRec
-- name    : Formalism.L2.G.reps_instRec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:51:44.111287+00:00
-- url     : https://prove2.me/theorems/c95dc923-7222-5048-9bdc-0eeb2a956c58
-- title:
--   G: reps inst Rec
-- statement:
--   The G construction uses the reps inst Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/InstRecFillG.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/InstRecFillG.lean#L93-L102

import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G Formalism.MainNotions.Inhab
variable {D : D7}

theorem Formalism.L2.G.reps_instRec (L : SizeData₂ D) (K : Consts) (Ce : ℝ) {p : ℕ} (hc : IsResidueClassZero D p) :
    ((reps (instRec L K Ce) p : Finset (HH D)) : Set (HH D)) = Set.range (bsH D.R.toFrame (hP D p)) := by sorry
