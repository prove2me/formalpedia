-- Prove2me | Theorems.hex_cc.hex_5a.Thm_Formalism_L2_G_neg_last_le_wRec
-- name    : Formalism.L2.G.neg_last_le_wRec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:19:14.647945+00:00
-- url     : https://prove2.me/theorems/cc5a59cf-6255-5ea9-8dba-79387361fd08
-- title:
--   G: neg last le w Rec
-- statement:
--   The G construction uses the neg last le w Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/LamMEqLamZero.lean#L85-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/LamMEqLamZero.lean#L85-L98

import Definitions.hex_09.hex_62.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_LevelGatherings
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_c9.hex_94.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_LamMEqLamZero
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

theorem Formalism.L2.G.neg_last_le_wRec (D : D7) (u : D.what₂.Word) (g : D.R.Psi) :
    -(lamRec D u g (Fin.last (D.R.k - 1))) ≤ wRec D u g 1 := by sorry
