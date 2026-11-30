-- Prove2me | Theorems.hex_61.hex_6d.Thm_UpperTheory_V_U3_exists_lieElement_middleBlockPart
-- name    : UpperTheory.V.U3.exists_lieElement_middleBlockPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:27.787793+00:00
-- url     : https://prove2.me/theorems/616d880f-a640-4d24-809c-5f14f885349c
-- title:
--   U3: exists lie Element middle Block Part
-- statement:
--   The U3 construction uses the exists lie Element middle Block Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsLieElementMiddleBlockPart.lean#L49-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsLieElementMiddleBlockPart.lean#L49-L114

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_9c.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsLieElementMiddleBlockPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.exists_lieElement_middleBlockPart :
    ∀ {G R : Type} [Group G] [CommRing R] (η : G →* ℤˣ) (r : G →* GG 3 R) (c : G), HasMult η r → η c = -1 → (r c).mat = 1 → Block η r →
      (∀ g ∈ η.ker, (corner (r g).mat).det = 1) →
      ∃ W : G →* GL (Fin 2) R, (∀ g, (W g : Matrix (Fin 2) (Fin 2) R) = Wfun r g) ∧ ∀ g, (W g : Matrix (Fin 2) (Fin 2) R).det = ((η g : ℤˣ) : ℤ) := by sorry
