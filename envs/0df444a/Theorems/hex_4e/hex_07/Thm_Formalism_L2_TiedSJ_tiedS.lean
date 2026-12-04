-- Prove2me | Theorems.hex_4e.hex_07.Thm_Formalism_L2_TiedSJ_tiedS
-- name    : Formalism.L2.TiedSJ.tiedS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:03:10.504178+00:00
-- url     : https://prove2.me/theorems/4e071326-012d-5587-9be3-11f3a18049e4
-- title:
--   Tied SJ: tied S
-- statement:
--   The Tied SJ construction uses the tied S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/RatioJoints/CharacterProductEqOne.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/RatioJoints/CharacterProductEqOne.lean#L58-L59

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_26.hex_b4.Def_Formalism_LocalToGlobal_RatioJoints_IsRatioAt
import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_c0.hex_85.Def_Formalism_LocalToGlobal_JointCharacters_SameChr
import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2
open Formalism.L2.Joints
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}

theorem Formalism.L2.TiedSJ.tiedS {ex : Extra D L hT Gi Gl K Y cX} (h : TiedSJ ex) : LinkedFamilyCondition ex := by sorry
