-- Prove2me | Theorems.hex_d7.hex_fa.Thm_Formalism_MainNotions_G_LatticeSystems_walk_clause
-- name    : Formalism.MainNotions.G.LatticeSystems.walk_clause
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:47:27.068535+00:00
-- url     : https://prove2.me/theorems/d7fa9982-b2d7-52a5-b550-4304817f338b
-- title:
--   Lattice Systems: walk clause
-- statement:
--   The Lattice Systems construction uses the walk clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L314-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L314-L325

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

theorem Formalism.MainNotions.G.LatticeSystems.walk_clause (G : GAtP p) (y : Fin G.P.nV → Module.End G.O G.Fn) (hy : ∀ v F, y v F = G.yv v F)
    (hcomm : ∀ (u v : Fin G.P.nV) (F : G.Fn), G.yv u (G.yv v F) = G.yv v (G.yv u F))
    (VV : Finset (Fin G.P.nV)) (t Sv : Fin G.P.nV → ℕ) (Dd S m : ℕ) (κ : Fin G.P.nV → ℝ)
    (hw : G.P.w ^ 2 = (p : G.O)) (hm : 1 ≤ m) (hS : ∀ v ∈ VV, Sv v ≤ S)
    (hR : RestWalk G VV t Dd κ) (β : ℕ) :
    AllButLE (p : G.O) G.Mna (prodIdeal G VV m Sv G.Mna)
      ⌊(G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1)⌋₊ (tau VV m Dd t + β * S) := by sorry
