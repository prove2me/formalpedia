-- Prove2me | Theorems.hex_8d.hex_05.Thm_Formalism_MainNotions_flipOneThree_Pf_invariant_sections_transport_GL
-- name    : Formalism.MainNotions.flipOneThree.Pf.invariant_sections_transport_GL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:46.616801+00:00
-- url     : https://prove2.me/theorems/8d05c587-4ce1-5f0a-8549-47950b31736d
-- title:
--   Pf: invariant sections transport GL
-- statement:
--   The Pf construction uses the invariant sections transport GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L42-L62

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

theorem Formalism.MainNotions.flipOneThree.Pf.invariant_sections_transport_GL (γ : GL (Fin (m + 1)) Kf) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (Λ : Submodule O (Fin (m + 1) → Kf)) (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
    (hF : F ∈ H0 O m lam Λ) : fuT γ lam F ∈ H0 O m lam (Λ.map (nt_phi O γ)) := by sorry
