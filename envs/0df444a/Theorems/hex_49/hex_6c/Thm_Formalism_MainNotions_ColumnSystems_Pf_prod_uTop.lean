-- Prove2me | Theorems.hex_49.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_uTop
-- name    : Formalism.MainNotions.ColumnSystems.Pf.prod_uTop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:24:24.891874+00:00
-- url     : https://prove2.me/theorems/496c1d7b-f481-54ba-aa16-0cd62b23abb9
-- title:
--   Pf: prod u Top
-- statement:
--   The Pf construction uses the prod u Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SegmentBlockOfMonomial.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SegmentBlockOfMonomial.lean#L9-L30

import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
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
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.prod_uTop {M : Type} [CommMonoid M] {s : ℕ} (S : SegData s) (f : Fin s → M) :
    ∏ i, f i = (∏ i : Fin s, if (i : ℕ) < S.sigma then f i else 1) * ∏ l : Fin S.t, f (uTop S l) := by sorry
