-- Prove2me | Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
-- name    : Formalism.MainNotions.FormalGroupSystem.NumCmp.k5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:21:55.511066+00:00
-- url     : https://prove2.me/theorems/cab44162-6c21-4622-ade8-a627bf57e094
-- title:
--   Num Cmp: k5
-- statement:
--   The Num Cmp construction uses the k5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean#L756-L757
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean#L756-L757

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_5f.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_Imports
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
attribute [instance] Pend.fieldKc Pend.algebraicConstant Pend.algKf

theorem Formalism.MainNotions.FormalGroupSystem.NumCmp.k5 {D : Formalism.BasicNotions.D7} {L : SizeData₂ D} {X : Inst D L} {Y : LatInst D} {K : Consts}
    (h : NumCmp D L X Y K) : SmallResidueCharComparison D L X Y K := by sorry
