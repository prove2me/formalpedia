-- Prove2me | Theorems.hex_9f.hex_dd.Thm_Formalism_MainNotions_G_LatticeSystems_js_mem
-- name    : Formalism.MainNotions.G.LatticeSystems.js_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:28.788206+00:00
-- url     : https://prove2.me/theorems/9fddac0f-7a41-5f25-b90e-82816003dc28
-- title:
--   Lattice Systems: js mem
-- statement:
--   The Lattice Systems construction uses the js mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3215-L3236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3215-L3236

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

theorem Formalism.MainNotions.G.LatticeSystems.js_mem (G : GAtP p) (Hv : G.P.Tup → Submodule G.O G.P.Xsp) (F : G.Fn) :
    F ∈ G.funMod Hv ↔ ∀ i : G.comp, (∀ L, G.P.IsLatTup L → F i L ∈ Hv L) ∧
      (∀ L, ¬ G.P.IsLatTup L → F i L = 0) ∧
      ∀ (γ : (G.lev i).Γ) (L : G.P.Tup),
        F i ((G.lev i).smul γ L) = ((G.lev i).χ γ : G.O) • (G.lev i).actX γ (F i L) := by sorry
