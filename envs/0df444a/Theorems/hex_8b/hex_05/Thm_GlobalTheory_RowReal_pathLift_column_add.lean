-- Prove2me | Theorems.hex_8b.hex_05.Thm_GlobalTheory_RowReal_pathLift_column_add
-- name    : GlobalTheory.RowReal.pathLift_column_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:12:16.803776+00:00
-- url     : https://prove2.me/theorems/8b051b4c-ac52-5f53-b6ec-887b28a5f878
-- title:
--   Row Real: path Lift column add
-- statement:
--   The Row Real construction uses the path Lift column add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GenPerMultilinear.lean#L63-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GenPerMultilinear.lean#L63-L94

import Mathlib
import Definitions.hex_33.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefPerEqGenPer
import Definitions.hex_0a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPerMultilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.RowReal
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : Vol G)

theorem GlobalTheory.RowReal.pathLift_column_add (t : T) : ∀ (n : ℕ) (f f' f'' : ∀ j : Fin n, Sch G (.col t j)) (j0 : Fin n),
    (∀ j, j ≠ j0 → f j = f'' j ∧ f' j = f'' j) → f'' j0 = f j0 + f' j0 → ∀ F : Fn G (.top 0),
    PathConv W M (colPath t n) (colFam t n f) F → PathConv W M (colPath t n) (colFam t n f') F →
    liftP W M (colPath t n) (colFam t n f'') F =
      liftP W M (colPath t n) (colFam t n f) F + liftP W M (colPath t n) (colFam t n f') F
  := by sorry
