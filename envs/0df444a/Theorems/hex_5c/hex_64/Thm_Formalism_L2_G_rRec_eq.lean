-- Prove2me | Theorems.hex_5c.hex_64.Thm_Formalism_L2_G_rRec_eq
-- name    : Formalism.L2.G.rRec_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:39:22.197745+00:00
-- url     : https://prove2.me/theorems/5c643138-ab4c-5291-b6ed-eb258b659ea3
-- title:
--   G: r Rec eq
-- statement:
--   The G construction uses the r Rec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/FillInstRecEqWj.lean#L45-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/FillInstRecEqWj.lean#L45-L45

import Definitions.hex_25.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_TauTopPlacesIff
import Definitions.hex_bb.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosCompatOfBase
import Definitions.hex_bc.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_RepTie
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_2c.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_FillInstRecEqWj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] LocPack.cW LocPack.dW LocPack.vW LocPack.fQ LocPack.aW LocPack.cO LocPack.dO LocPack.vO LocPack.fK
  LocPack.aO

theorem Formalism.L2.G.rRec_eq {D : D7} (L : SizeData₂ D) (p : ℕ) : rRec L p = rSc L.sc D.R.k p := by sorry
