-- Prove2me | Theorems.hex_bd.hex_26.Thm_Formalism_MainNotions_flipOneThree_Pf_fu_twist
-- name    : Formalism.MainNotions.flipOneThree.Pf.fu_twist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:03:33.314679+00:00
-- url     : https://prove2.me/theorems/bd26226f-fbfd-5ed5-8f83-a1bd5c3bc1bd
-- title:
--   Pf: fu twist
-- statement:
--   The Pf construction uses the fu twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L75-L78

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

theorem Formalism.MainNotions.flipOneThree.Pf.fu_twist (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) (g : GL (Fin k) Qq) (x : Fin k → Qq) :
    twistVec ι σ s (nt_phi W g x) = nt_phi O (fuG ι σ s g) (twistVec ι σ s x) := by sorry
