-- Prove2me | Theorems.hex_59.hex_83.Thm_Formalism_IndefR_Eqv_actO_add
-- name    : Formalism.IndefR.Eqv.actO_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:38:59.123299+00:00
-- url     : https://prove2.me/theorems/59831400-b8c2-5ccd-aeef-ba71b94e3ddd
-- title:
--   Eqv: act O add
-- statement:
--   The Eqv construction uses the act O add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EFinSmulEqOfFinPart.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EFinSmulEqOfFinPart.lean#L21-L24

import Definitions.hex_80.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SumMLSqLeSq
import Definitions.hex_53.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthNorm
import Definitions.hex_8a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EFinSmulEqOfFinPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}

theorem Formalism.IndefR.Eqv.actO_add (g : GA D S) (h : GA D T) (x y : WO S T) :
    actO S T g h (x + y) = actO S T g h x + actO S T g h y := by sorry
