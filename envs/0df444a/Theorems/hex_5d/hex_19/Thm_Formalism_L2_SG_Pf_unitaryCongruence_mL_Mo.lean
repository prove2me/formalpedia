-- Prove2me | Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
-- name    : Formalism.L2.SG.Pf.unitaryCongruence.mL_Mo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:14:58.844541+00:00
-- url     : https://prove2.me/theorems/5d192a76-b0bf-45df-b4d1-fcec451fb752
-- title:
--   unitary Congruence: m L Mo
-- statement:
--   The unitary Congruence construction uses the m L Mo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L52-L53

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.unitaryCongruence.mL_Mo {g : ℕ} {S : Set (VA I)} : mL I g ≤ Mo I g S := by sorry
