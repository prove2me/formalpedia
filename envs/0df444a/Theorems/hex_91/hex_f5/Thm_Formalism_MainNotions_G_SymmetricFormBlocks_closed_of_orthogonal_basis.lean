-- Prove2me | Theorems.hex_91.hex_f5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_orthogonal_basis
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_orthogonal_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:53:37.190073+00:00
-- url     : https://prove2.me/theorems/91f5adcc-8214-5b04-bd47-fa48bd23f7f5
-- title:
--   Symmetric Form Blocks: closed of orthogonal basis
-- statement:
--   The Symmetric Form Blocks construction uses the closed of orthogonal basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfOrthogonalBasis.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfOrthogonalBasis.lean#L8-L10

import Definitions.hex_7f.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalLattice
import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Definitions.hex_a2.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalBasis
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_orthogonal_basis (D : Formalism.BasicNotions.D7) (hB : OrthBasisLat) (hG : GoodLeSmall) (h : SymmetryWindowOnAdmissible D) :
    Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D := by sorry
