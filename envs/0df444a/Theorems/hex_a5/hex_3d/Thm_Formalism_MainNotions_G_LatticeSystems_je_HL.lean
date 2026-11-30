-- Prove2me | Theorems.hex_a5.hex_3d.Thm_Formalism_MainNotions_G_LatticeSystems_je_HL
-- name    : Formalism.MainNotions.G.LatticeSystems.je_HL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:11.475011+00:00
-- url     : https://prove2.me/theorems/a53ddcdf-4b02-5b23-aed6-735e89908b74
-- title:
--   Lattice Systems: je HL
-- statement:
--   The Lattice Systems construction uses the je HL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3077-L3081
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3077-L3081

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.je_HL (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (Lv : Lat G v)
    (hLv : IsLattice (G.P.W v) Lv) (x : Vsp G.Kf (G.P.lam0 v))
    (hx : x ∈ HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv) :
    je_locV G v A x ∈ HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) (Lv.map (nt_phi (G.P.W v) A)) := by sorry
