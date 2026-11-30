-- Prove2me | Theorems.hex_bd.hex_22.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_legendre
-- name    : Formalism.RepresentationBoundsCohomology.N2.Size.legendre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:06:37.773959+00:00
-- url     : https://prove2.me/theorems/bd229334-be70-4d1c-899e-c245183e88c8
-- title:
--   Size: legendre
-- statement:
--   The Size construction uses the legendre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L96-L98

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
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem Formalism.RepresentationBoundsCohomology.N2.Size.legendre (n : ℕ) : (ℓ - 1) * padicValNat ℓ n.factorial ≤ n := by sorry
