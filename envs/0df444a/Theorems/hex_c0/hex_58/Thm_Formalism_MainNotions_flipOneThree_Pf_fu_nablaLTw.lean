-- Prove2me | Theorems.hex_c0.hex_58.Thm_Formalism_MainNotions_flipOneThree_Pf_fu_nablaLTw
-- name    : Formalism.MainNotions.flipOneThree.Pf.fu_nablaLTw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:00:02.121922+00:00
-- url     : https://prove2.me/theorems/c058ce3d-f131-57d0-ae3e-fd711dc329f3
-- title:
--   Pf: fu nabla LTw
-- statement:
--   The Pf construction uses the fu nabla LTw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L24-L40

import Definitions.hex_26.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeIndep
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
variable {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.fu_nablaLTw (γ : GL (Fin (m + 1)) Kf) (lam : Fin (m + 1) → ℤ) (h : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf)
    (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) (hF : F ∈ nablaLTw O Kf m lam h) :
    fuT γ lam F ∈ nablaLTw O Kf m lam ((γ : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) * h) := by sorry
