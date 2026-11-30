-- Prove2me | Theorems.hex_75.hex_40.Thm_Formalism_L2_G_Model_invT_mul_D
-- name    : Formalism.L2.G.Model.invT_mul_D
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:35:52.035085+00:00
-- url     : https://prove2.me/theorems/7540ee21-2280-5963-a4f3-16373697423e
-- title:
--   Model: inv T mul D
-- statement:
--   The Model construction uses the inv T mul D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideEdge.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideEdge.lean#L69-L77

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.L2.G.Model.invT_mul_D (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) (r : ℕ) (c : Qq) (hc : c ≠ 0) :
    ((g * lb_D k r c)⁻¹).transpose = (g⁻¹).transpose * dE k r c := by sorry
