-- Prove2me | Theorems.hex_c7.hex_9a.Thm_Formalism_MainNotions_G_LatticeSystems_jLocal
-- name    : Formalism.MainNotions.G.LatticeSystems.jLocal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:46:51.187266+00:00
-- url     : https://prove2.me/theorems/c79ababa-61e6-5098-ab0b-6b33f53c1ad5
-- title:
--   Lattice Systems: j Local
-- statement:
--   The Lattice Systems construction uses the j Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3972-L4062
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3972-L4062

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
open Pointwise
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.jLocal (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd cStar : ℕ)
    (κ : Fin G.P.nV → ℝ) (_hB : B.Nonempty) (hc : 4 * (Dd + 1) ≤ cStar) (hD : JDelta G)
    (hS1 : JStep1 G t B (Dd + 1)) (hSm : ∀ v ∈ B, JSmith G v (t v) Dd cStar (κ v))
    (hBase : ∀ v, JBase G v) : JLocal G t B Dd κ := by sorry
