-- Prove2me | Theorems.hex_99.hex_da.Thm_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg
-- name    : Formalism.MainNotions.G.LatticeSystems.kappa_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:54:20.755127+00:00
-- url     : https://prove2.me/theorems/99da315f-a374-4322-8cb4-34138984df58
-- title:
--   Lattice Systems: kappa nonneg
-- statement:
--   The Lattice Systems construction uses the kappa nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L370-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L370-L391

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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.LatticeSystems.kappa_nonneg {p : ℕ} (G : GAtP p) (v : Fin G.P.nV) (t Dd cStar : ℕ) (κ : ℝ)
    (h : LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v)
      G.P.w G.P.r (G.P.lam0 v) t Dd κ cStar) :
    0 ≤ κ ∨ dimV G.Kf (G.P.lam0 v) = 0 := by sorry
