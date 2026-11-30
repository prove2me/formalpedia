-- Prove2me | Theorems.hex_81.hex_34.Thm_GroundTheory_Global_infiniteDecomposition_smul_def
-- name    : GroundTheory.Global.infiniteDecomposition_smul_def
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:01:25.359583+00:00
-- url     : https://prove2.me/theorems/8134c651-6467-5b5a-8a4b-4edca2f532ec
-- title:
--   Global: infinite Decomposition smul def
-- statement:
--   The Global construction uses the infinite Decomposition smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/LocalHerbrandInfinite.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/LocalHerbrandInfinite.lean#L105-L107

import Mathlib
import Definitions.hex_f5.hex_08.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrand
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion GroundTheory.GroupCoh
open scoped NumberField.LiesOver
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (w : InfinitePlace L)
variable {w}
variable (w)
variable {w}

theorem GroundTheory.Global.infiniteDecomposition_smul_def (σ : MulAction.stabilizer Gal(L/K) w) (x : w.Completion) :
    σ • x = completionRingHomOf σ.2 x := by sorry
