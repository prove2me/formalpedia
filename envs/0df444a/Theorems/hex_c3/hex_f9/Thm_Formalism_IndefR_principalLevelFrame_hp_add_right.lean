-- Prove2me | Theorems.hex_c3.hex_f9.Thm_Formalism_IndefR_principalLevelFrame_hp_add_right
-- name    : Formalism.IndefR.principalLevelFrame.hp_add_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:25:25.748164+00:00
-- url     : https://prove2.me/theorems/c3f9d93e-d5bc-5d87-b0a0-72a038debcea
-- title:
--   principal Level Frame: hp add right
-- statement:
--   The principal Level Frame construction uses the hp add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsotInLeOfIntw.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsotInLeOfIntw.lean#L16-L23

import Definitions.hex_af.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_CompZeroOfOrth
import Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem Formalism.IndefR.principalLevelFrame.hp_add_right {C : Submodule ℂ A} {ip : A → A → ℂ} (hp : PeterssonHilbertSpace.IsHermPos C ip) (x y z : C) :
    ip x ((y : A) + z) = ip x y + ip x z := by sorry
