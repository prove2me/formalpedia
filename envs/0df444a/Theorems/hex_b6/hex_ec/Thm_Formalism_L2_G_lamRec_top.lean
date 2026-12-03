-- Prove2me | Theorems.hex_b6.hex_ec.Thm_Formalism_L2_G_lamRec_top
-- name    : Formalism.L2.G.lamRec_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:27.360194+00:00
-- url     : https://prove2.me/theorems/b6ec5d86-6e45-58e4-bc2f-f7645081537d
-- title:
--   G: lam Rec top
-- statement:
--   The G construction uses the lam Rec top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/WLeWjOne.lean#L51-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/WLeWjOne.lean#L51-L75

import Definitions.hex_b6.hex_38.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_CloudBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.G

theorem Formalism.L2.G.lamRec_top {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) (g : D.R.Psi) (t : D.host.TT)
    (ht : (g : D.R.GG) = D.R.tau1 t) :
    lamRec D u g 0 = L.aT t ∧ lamRec D u g (Fin.last _) = -L.bT t := by sorry
