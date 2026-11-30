-- Prove2me | Theorems.hex_71.hex_83.Thm_Formalism_MainNotions_flipOneThree_Pf_twist_tr
-- name    : Formalism.MainNotions.flipOneThree.Pf.twist_tr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:03:54.114186+00:00
-- url     : https://prove2.me/theorems/71834c09-8dea-5eae-9d76-311a3266de98
-- title:
--   Pf: twist tr
-- statement:
--   The Pf construction uses the twist tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L122-L126

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {R₁ R₂ : RS p n'} (I : RSIso R₁ R₂)

theorem Formalism.MainNotions.flipOneThree.Pf.twist_tr (s : ℕ) {k : ℕ} (v : Fin k → R₁.Qq) :
    (fun i => I.φK (twistVec R₁.ι R₁.σ s v i)) = twistVec R₂.ι R₂.σ s (fun i => I.φQ (v i)) := by sorry
