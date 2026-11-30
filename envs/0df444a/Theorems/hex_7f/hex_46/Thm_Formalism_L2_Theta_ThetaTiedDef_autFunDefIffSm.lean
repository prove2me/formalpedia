-- Prove2me | Theorems.hex_7f.hex_46.Thm_Formalism_L2_Theta_ThetaTiedDef_autFunDefIffSm
-- name    : Formalism.L2.Theta.ThetaTiedDef.autFunDefIffSm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:54.489973+00:00
-- url     : https://prove2.me/theorems/7f462b1f-670d-59f8-a2db-a8c479754a89
-- title:
--   Theta Tied Def: aut Fun Def Iff Sm
-- statement:
--   The Theta Tied Def construction uses the aut Fun Def Iff Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/TiedDef.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/TiedDef.lean#L59-L62

import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : ThetaX D}

theorem Formalism.L2.Theta.ThetaTiedDef.autFunDefIffSm {T : ThetaTied D X} (h : ThetaTiedDef T) (sm : ThetaSmoothnessCondition T) : AutFunDefIffSm D := by sorry
