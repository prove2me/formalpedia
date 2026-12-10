-- Prove2me | Theorems.hex_a3.hex_a2.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_odd
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ioD_odd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:40:38.909938+00:00
-- url     : https://prove2.me/theorems/a3a2e47f-059e-543c-963e-8755ea330bff
-- title:
--   Pf: io D odd
-- statement:
--   The Pf construction uses the io D odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDScalLast.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDScalLast.lean#L38-L52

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
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] (β : GlobalTheory X) (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.ioD_odd (i : Fin (segS X.TT j)) (e : ℕ) (he : e < 2) (a : Fin (2 * segS X.TT j + 1 + 1)) (ha : (a : ℕ) = 2 * i + e)
    (c : Fin X.m) :
    ioD O C0 CE1 CE2 mu X β j (MvPolynomial.X (Sum.inl (a, c))) =
      MvPolynomial.X ((topOdd X j i, decide (e = 0)), c.succ) ^ (X.seg C0 CE1 CE2 j).P X.p i := by sorry
