-- Prove2me | Theorems.hex_d8.hex_3c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_orthogonal_lattice
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_orthogonal_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:52:21.050302+00:00
-- url     : https://prove2.me/theorems/d83ccd8c-89d2-5914-977d-75b25d05e296
-- title:
--   Symmetric Form Blocks: closed of orthogonal lattice
-- statement:
--   The Symmetric Form Blocks construction uses the closed of orthogonal lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfOrthogonalLattice.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfOrthogonalLattice.lean#L8-L9

import Definitions.hex_4c.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowOnAdmissible
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
import Definitions.hex_7f.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks

theorem Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_orthogonal_lattice (D : Formalism.BasicNotions.D7) (hO : OrthLat) (h : SymmetryWindowOnAdmissible D) : Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D := by sorry
