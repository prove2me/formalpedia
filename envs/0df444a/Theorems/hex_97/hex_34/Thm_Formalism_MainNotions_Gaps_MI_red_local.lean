-- Prove2me | Theorems.hex_97.hex_34.Thm_Formalism_MainNotions_Gaps_MI_red_local
-- name    : Formalism.MainNotions.Gaps.MI.red_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:02:03.618205+00:00
-- url     : https://prove2.me/theorems/973463fe-9111-5b09-b366-3941d80d233a
-- title:
--   MI: red local
-- statement:
--   The MI construction uses the red local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralRed.lean#L67-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralRed.lean#L67-L135

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI

theorem Formalism.MainNotions.Gaps.MI.red_local {R K : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (k g : ℕ) (hg : g.Prime)
    (φ : R →+* ZMod g) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (L : Submodule R (Fin k → K)) [Submodule.IsLattice K L]
    (G : Subgroup ((Fin k → K) ≃ₗ[K] (Fin k → K)))
    (hG : ∀ a ∈ G, ∀ x ∈ L, a x ∈ L) :
    ∃ ρ : G →* GL (Fin k) (ZMod g), ∀ a : G, IsOfFinOrder a →
      (∃ N : ℕ, ρ a ^ (g ^ N) = 1) → ∃ N : ℕ, a ^ (g ^ N) = 1 := by sorry
