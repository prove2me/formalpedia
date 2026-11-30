-- Prove2me | Theorems.hex_9b.hex_00.Thm_Formalism_MainNotions_G_LatticeSystems_esymm_clause
-- name    : Formalism.MainNotions.G.LatticeSystems.esymm_clause
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:40.236128+00:00
-- url     : https://prove2.me/theorems/9b00dd89-12b0-5a4e-a913-a4141520df0f
-- title:
--   Lattice Systems: esymm clause
-- statement:
--   The Lattice Systems construction uses the esymm clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L50-L62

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
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.esymm_clause {ι : Type} (VV : Finset ι) (κ : ι → ℝ) (hκ : ∀ v ∈ VV, 0 ≤ κ v) (m d k : ℕ) :
    (d : ℝ) * (m : ℝ) ^ k * esymmOn VV κ k ≤
      (d : ℝ) * ((m : ℝ) * ∑ v ∈ VV, κ v) ^ k / (k.factorial : ℝ) := by sorry
