-- Prove2me | Theorems.hex_81.hex_4f.Thm_UpperTheory_V_U3_mat_gstar
-- name    : UpperTheory.V.U3.mat_gstar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:42:02.709694+00:00
-- url     : https://prove2.me/theorems/814f83eb-9901-4f3f-a428-2876164b11f0
-- title:
--   U3: mat gstar
-- statement:
--   The U3 construction uses the mat gstar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MatGstar.lean#L5-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MatGstar.lean#L5-L22

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_21.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MatGstar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.mat_gstar :
    ∀ {G R : Type} [Group G] [CommRing R] {m : ℕ} (r : G →* GG m R) (c g : G), (r c).mat = 1 → (r c).right = -1 → (r g).right = 1 →
    (r (gstar c g)).mat = Jmat R m * (r g).matᵀ * Jmat R m ∧ (r (gstar c g)).right = 1 := by sorry
