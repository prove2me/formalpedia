-- Prove2me | Theorems.hex_8b.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_sub
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wh_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:46:49.710331+00:00
-- url     : https://prove2.me/theorems/8b7fe160-e0f4-53fa-bec1-3cdef8840534
-- title:
--   Pf: wh sub
-- statement:
--   The Pf construction uses the wh sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NormalWeightCovectorZero.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NormalWeightCovectorZero.lean#L36-L43

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc}
variable {K : Type} [CommRing K] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.wh_sub {wt : σ → ℕ} {n : ℕ} {P Q : MvPolynomial σ K} (hP : IsWeightedHomogeneous wt P n)
    (hQ : IsWeightedHomogeneous wt Q n) : IsWeightedHomogeneous wt (P - Q) n := by sorry
