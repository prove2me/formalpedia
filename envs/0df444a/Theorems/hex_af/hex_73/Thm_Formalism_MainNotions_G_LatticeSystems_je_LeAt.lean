-- Prove2me | Theorems.hex_af.hex_73.Thm_Formalism_MainNotions_G_LatticeSystems_je_LeAt
-- name    : Formalism.MainNotions.G.LatticeSystems.je_LeAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:19.135461+00:00
-- url     : https://prove2.me/theorems/af7308d5-5fda-5caf-ad6e-4d6854d88e0b
-- title:
--   Lattice Systems: je Le At
-- statement:
--   The Lattice Systems construction uses the je Le At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3021-L3036
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3021-L3036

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

theorem Formalism.MainNotions.G.LatticeSystems.je_LeAt (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (s : Fin (G.P.n' v))
    (S T : Lat G v) :
    LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val (⟨S.map (nt_phi (G.P.W v) A), T.map (nt_phi (G.P.W v) A)⟩ :
        Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) =
      (LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val (⟨S, T⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))).map
        ((Matrix.mulVecLin (je_g G v A s)).restrictScalars G.O) := by sorry
