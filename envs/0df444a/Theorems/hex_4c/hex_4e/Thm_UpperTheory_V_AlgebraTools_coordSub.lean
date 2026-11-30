-- Prove2me | Theorems.hex_4c.hex_4e.Thm_UpperTheory_V_AlgebraTools_coordSub
-- name    : UpperTheory.V.AlgebraTools.coordSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:07.932272+00:00
-- url     : https://prove2.me/theorems/4c4efbae-4696-5486-b77b-6d1353246cda
-- title:
--   Algebra Tools: coord Sub
-- statement:
--   The Algebra Tools construction uses the coord Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/CoordSub.lean#L5-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/CoordSub.lean#L5-L30

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_CoordSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.coordSub :
    ∀ (C ι : Type) [CommRing C] [Fintype ι] [DecidableEq ι] (d : ι → C), (∀ i j, i ≠ j → IsUnit (d i - d j)) →
      ∀ W : Submodule C (ι → C), (∀ w ∈ W, diagonal d *ᵥ w ∈ W) → ∀ w ∈ W, ∀ i, Pi.single i (w i) ∈ W := by sorry
