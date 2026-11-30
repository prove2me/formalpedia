-- Prove2me | Theorems.hex_ac.hex_60.Thm_Formalism_MainNotions_flipOneThree_Pf_fu_LeAt
-- name    : Formalism.MainNotions.flipOneThree.Pf.fu_LeAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:58.203935+00:00
-- url     : https://prove2.me/theorems/ac60fd90-95c5-5e00-ad18-ff5153aace86
-- title:
--   Pf: fu Le At
-- statement:
--   The Pf construction uses the fu Le At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L87-L97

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
variable {W Qq O Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [Field Kf] [Algebra O Kf] {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.fu_LeAt (p : ℕ) (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O) (s : ℕ) (g : GL (Fin k) Qq) (e : Edge W Qq k) :
    LeAt p ι σ w s (mapE g e) = (LeAt p ι σ w s e).map (nt_phi O (fuG ι σ s g)) := by sorry
