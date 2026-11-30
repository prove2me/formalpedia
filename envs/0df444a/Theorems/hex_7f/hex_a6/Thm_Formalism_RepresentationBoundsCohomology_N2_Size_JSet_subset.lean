-- Prove2me | Theorems.hex_7f.hex_a6.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_JSet_subset
-- name    : Formalism.RepresentationBoundsCohomology.N2.Size.JSet_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:09:04.499803+00:00
-- url     : https://prove2.me/theorems/7fa644cc-bd41-5028-b847-d25a716f2574
-- title:
--   Size: JSet subset
-- statement:
--   The Size construction uses the JSet subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L7-L16

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.Size
open Finset

theorem Formalism.RepresentationBoundsCohomology.N2.Size.JSet_subset (M h : ℕ) (jumps : Finset ℤ) (hj : ∀ a ∈ jumps, -(M : ℤ) ≤ a ∧ a ≤ h) :
    JSet jumps M ⊆ Icc (1 - (M : ℤ)) ((h : ℤ) + M) := by sorry
