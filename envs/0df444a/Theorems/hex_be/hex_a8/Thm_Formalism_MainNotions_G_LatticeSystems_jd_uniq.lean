-- Prove2me | Theorems.hex_be.hex_a8.Thm_Formalism_MainNotions_G_LatticeSystems_jd_uniq
-- name    : Formalism.MainNotions.G.LatticeSystems.jd_uniq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:46:51.12337+00:00
-- url     : https://prove2.me/theorems/bea8cad4-da4e-5208-8144-c7b72f4d6348
-- title:
--   Lattice Systems: jd uniq
-- statement:
--   The Lattice Systems construction uses the jd uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2708-L2712
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2708-L2712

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

theorem Formalism.MainNotions.G.LatticeSystems.jd_uniq (G : GAtP p) (h1 : G.TrivStab) (i : G.comp) (L0 : G.P.Tup) (hL0 : G.P.IsLatTup L0)
    (γ γ' : (G.lev i).Γ) (h : (G.lev i).smul γ L0 = (G.lev i).smul γ' L0) : γ = γ' := by sorry
