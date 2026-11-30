-- Prove2me | Theorems.hex_80.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul
-- name    : Formalism.MainNotions.G.LatticeSystems.jd_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:35:36.146411+00:00
-- url     : https://prove2.me/theorems/800c6a73-d442-4f57-bbec-4b4016569294
-- title:
--   Lattice Systems: jd smul
-- statement:
--   The Lattice Systems construction uses the jd smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2692-L2699
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2692-L2699

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.jd_smul (G : GAtP p) (i : G.comp) (L0 : G.P.Tup) (c : G.O) (ξ : G.P.Xsp) :
    delta G i L0 (c • ξ) = c • delta G i L0 ξ := by sorry
