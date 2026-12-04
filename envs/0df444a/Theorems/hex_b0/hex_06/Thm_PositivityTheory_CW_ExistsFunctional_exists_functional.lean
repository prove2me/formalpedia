-- Prove2me | Theorems.hex_b0.hex_06.Thm_PositivityTheory_CW_ExistsFunctional_exists_functional
-- name    : PositivityTheory.CW.ExistsFunctional.exists_functional
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:44.127608+00:00
-- url     : https://prove2.me/theorems/b0068ba8-ac05-5aba-80f8-272c1c4b15aa
-- title:
--   Exists Functional: exists functional
-- statement:
--   The Exists Functional construction uses the exists functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ExponentialKSet.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ExponentialKSet.lean#L10-L34

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_e0.hex_3e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ExponentialKSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.ExistsFunctional

theorem PositivityTheory.CW.ExistsFunctional.exists_functional {E : Type} [AddCommGroup E] [Module ℂ E] (q : Seminorm ℂ E) {x₀ : E} (hx : q x₀ ≠ 0) :
    ∃ φ : Module.Dual ℂ E, φ x₀ ≠ 0 ∧ ∀ x, ‖φ x‖ ≤ q x := by sorry
