-- Prove2me | Theorems.hex_d8.hex_e3.Thm_Formalism_L2_G_Model_scale_mono
-- name    : Formalism.L2.G.Model.scale_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:51:19.428971+00:00
-- url     : https://prove2.me/theorems/d8e35793-1c83-5309-8eca-6d3a192eb314
-- title:
--   Model: scale mono
-- statement:
--   The Model construction uses the scale mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSide.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSide.lean#L23-L25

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

theorem Formalism.L2.G.Model.scale_mono (a : Kf) {A B : Submodule O X} (h : A ≤ B) : scale a A ≤ scale a B := by sorry
