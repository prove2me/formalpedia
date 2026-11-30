-- Prove2me | Theorems.hex_50.hex_1f.Thm_Formalism_L2_SG_Pf_reference_frame_congruences
-- name    : Formalism.L2.SG.Pf.reference_frame_congruences
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:19:37.885644+00:00
-- url     : https://prove2.me/theorems/501f893c-c770-4eef-8478-5882ce27f3ba
-- title:
--   Pf: reference frame congruences
-- statement:
--   The Pf construction uses the reference frame congruences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L627-L638
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L627-L638

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.reference_frame_congruences :
    (∀ a b, a ≠ b → ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) (X.e0 b))) ∧
    (∀ a, ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) X.z0)) ∧
    (∀ i a, ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (X.e0 a))) ∧
    (∀ i j, i ≠ j → ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (X.bw j))) := by sorry
