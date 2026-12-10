-- Prove2me | Theorems.hex_5f.hex_15.Thm_Formalism_MainNotions_ColumnSystems_Pf_uTop_sum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.uTop_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:40:55.843416+00:00
-- url     : https://prove2.me/theorems/5f1578f2-8f24-52c7-83d8-6316afb91add
-- title:
--   Pf: u Top sum
-- statement:
--   The Pf construction uses the u Top sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDScalLast.lean#L96-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDScalLast.lean#L96-L123

import Definitions.hex_30.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoBlockNeZero
import Definitions.hex_78.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDScalLast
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

theorem Formalism.MainNotions.ColumnSystems.Pf.uTop_sum {s : ℕ} {M : Type} [AddCommMonoid M] (S : SegData s) (F : Fin s → M) :
    ∑ l : Fin S.t, F (uTop S l) = ∑ i : Fin s, if (i : ℕ) < S.sigma then 0 else F i := by sorry
