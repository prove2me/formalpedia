-- Prove2me | Theorems.hex_b1.hex_2a.Thm_GroundTheory_Global_eq_of_ker_le_of_natCard_le_two
-- name    : GroundTheory.Global.eq_of_ker_le_of_natCard_le_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:32:21.901735+00:00
-- url     : https://prove2.me/theorems/b12a053c-b36e-5618-a923-0e499fd111f1
-- title:
--   Global: eq of ker le of nat Card le two
-- statement:
--   The Global construction uses the eq of ker le of nat Card le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlacesQuadratic.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlacesQuadratic.lean#L13-L36

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section

theorem GroundTheory.Global.eq_of_ker_le_of_natCard_le_two {A B : Type*} [Group A] [Group B] [Finite B]
    (hB : Nat.card B ≤ 2) {f g : A →* B} (hfg : f.ker ≤ g.ker) {y : A} (hy : g y ≠ 1) : f = g := by sorry
