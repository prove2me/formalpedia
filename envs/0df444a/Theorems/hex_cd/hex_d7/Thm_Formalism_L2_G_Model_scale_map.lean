-- Prove2me | Theorems.hex_cd.hex_d7.Thm_Formalism_L2_G_Model_scale_map
-- name    : Formalism.L2.G.Model.scale_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:51:20.673532+00:00
-- url     : https://prove2.me/theorems/cdd77785-8447-5d75-897f-e691f1bf8fb7
-- title:
--   Model: scale map
-- statement:
--   The Model construction uses the scale map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSide.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSide.lean#L15-L21

import Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
import Definitions.hex_60.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {O Kf X Y : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X] [Module O X]
  [IsScalarTower O Kf X] [AddCommGroup Y] [Module Kf Y] [Module O Y] [IsScalarTower O Kf Y]

theorem Formalism.L2.G.Model.scale_map (a : Kf) (A : Submodule O X) (Ψ : X →ₗ[Kf] Y) :
    (scale a A).map (Ψ.restrictScalars O) = scale a (A.map (Ψ.restrictScalars O)) := by sorry
