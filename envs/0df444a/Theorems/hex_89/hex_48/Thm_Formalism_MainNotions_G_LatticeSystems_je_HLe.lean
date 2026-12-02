-- Prove2me | Theorems.hex_89.hex_48.Thm_Formalism_MainNotions_G_LatticeSystems_je_HLe
-- name    : Formalism.MainNotions.G.LatticeSystems.je_HLe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:14.342137+00:00
-- url     : https://prove2.me/theorems/8948ea66-3677-59c0-895a-5186ed90305b
-- title:
--   Lattice Systems: je HLe
-- statement:
--   The Lattice Systems construction uses the je HLe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3083-L3090
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3083-L3090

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

theorem Formalism.MainNotions.G.LatticeSystems.je_HLe (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (S T : Lat G v)
    (he : IsEdge p (G.P.n' v) G.P.r (⟨S, T⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)))
    (x : Vsp G.Kf (G.P.lam0 v))
    (hx : x ∈ HLe (O := G.O) p (G.P.ι v) (G.P.σ v) G.P.w (G.P.lam0 v)
      (⟨S, T⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))) :
    je_locV G v A x ∈ HLe (O := G.O) p (G.P.ι v) (G.P.σ v) G.P.w (G.P.lam0 v)
      (⟨S.map (nt_phi (G.P.W v) A), T.map (nt_phi (G.P.W v) A)⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) := by sorry
