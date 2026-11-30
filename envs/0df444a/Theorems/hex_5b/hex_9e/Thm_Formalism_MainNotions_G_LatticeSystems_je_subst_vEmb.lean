-- Prove2me | Theorems.hex_5b.hex_9e.Thm_Formalism_MainNotions_G_LatticeSystems_je_subst_vEmb
-- name    : Formalism.MainNotions.G.LatticeSystems.je_subst_vEmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:20.506642+00:00
-- url     : https://prove2.me/theorems/5b9e42b2-cf8f-58d0-b464-2738811282a9
-- title:
--   Lattice Systems: je subst v Emb
-- statement:
--   The Lattice Systems construction uses the je subst v Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3139-L3146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3139-L3146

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

theorem Formalism.MainNotions.G.LatticeSystems.je_subst_vEmb (G : GAtP p)
    (Gm : ∀ v, Fin (G.P.n' v) → Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) G.Kf) (v : Fin G.P.nV) (F : Pol G v) :
    G.P.subst Gm (G.P.vEmb v F) = G.P.vEmb v (blockAct G.Kf (Gm v) F) := by sorry
