-- Prove2me | Theorems.hex_cb.hex_ed.Thm_Formalism_MainNotions_G_LatticeSystems_jl_span
-- name    : Formalism.MainNotions.G.LatticeSystems.jl_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:27.40474+00:00
-- url     : https://prove2.me/theorems/cbedbf98-6ecc-5dc2-9258-f63e4af6837a
-- title:
--   Lattice Systems: jl span
-- statement:
--   The Lattice Systems construction uses the jl span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3932-L3955
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3932-L3955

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

theorem Formalism.MainNotions.G.LatticeSystems.jl_span (G : GAtP p) (d : Fin G.P.nV → ℕ) (β : ∀ v, Fin (d v) → Pol G v) (S : Submodule G.O G.P.Xsp)
    (h : ∀ a : ∀ v, Fin (d v), ∏ v, G.P.vEmb v (β v (a v)) ∈ S) :
    G.P.tenV (fun v => Submodule.span G.O (Set.range (β v))) ≤ S := by sorry
