-- Prove2me | Theorems.hex_cc.hex_93.Thm_Formalism_MainNotions_G_LatticeSystems_la_H_le_V
-- name    : Formalism.MainNotions.G.LatticeSystems.la_H_le_V
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:35:16.367239+00:00
-- url     : https://prove2.me/theorems/cc935d04-a4c2-53c8-9b93-67233063b0ca
-- title:
--   Lattice Systems: la H le V
-- statement:
--   The Lattice Systems construction uses the la H le V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1325-L1343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1325-L1343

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.la_H_le_V (G : GAtP p) (v : Fin G.P.nV) (Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v))
    (hLv : IsLattice (G.P.W v) Lv) :
    ∀ z ∈ Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val Lv), z ∈ Vsp G.Kf (G.P.lam0 v) := by sorry
