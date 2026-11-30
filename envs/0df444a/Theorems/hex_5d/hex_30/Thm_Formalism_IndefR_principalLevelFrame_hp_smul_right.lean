-- Prove2me | Theorems.hex_5d.hex_30.Thm_Formalism_IndefR_principalLevelFrame_hp_smul_right
-- name    : Formalism.IndefR.principalLevelFrame.hp_smul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:23:35.834336+00:00
-- url     : https://prove2.me/theorems/5d30530c-3d3e-5918-8628-9ac2430dc379
-- title:
--   principal Level Frame: hp smul right
-- statement:
--   The principal Level Frame construction uses the hp smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinIndepOfOrth.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinIndepOfOrth.lean#L92-L102

import Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
import Definitions.hex_c2.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LinIndepOfOrth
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

theorem Formalism.IndefR.principalLevelFrame.hp_smul_right {C : Submodule ℂ A} {ip : A → A → ℂ} (hp : PeterssonHilbertSpace.IsHermPos C ip) (x y : C) (a : ℂ) :
    ip x (a • (y : A)) = a * ip x y := by sorry
