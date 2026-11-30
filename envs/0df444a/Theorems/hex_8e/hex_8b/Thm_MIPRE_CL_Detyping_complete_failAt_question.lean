-- Prove2me | Theorems.hex_8e.hex_8b.Thm_MIPRE_CL_Detyping_complete_failAt_question
-- name    : MIPRE.CL.Detyping.complete_failAt_question
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:12:52.748394+00:00
-- url     : https://prove2.me/theorems/8e8b1de7-0139-470a-8788-4da4250aaca1
-- title:
--   On valid views the completed strategy has exactly the original conditional failure
-- statement:
--   A statement of the module `MIPRE.Foundations.CL.DetypingComplete` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). PCC completeness of finite-game detyping. The complete strategy uses the input strategy's dimension and one common measurement rule for both players. Invalid local graph views select a constant measurement. On jointly valid views, the original strategy is played on the same ordered edge and common content seed.
--
--   On valid views the completed strategy has exactly the original conditional failure.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.CL
--   open MIPRE.CL.Detyping
--   open Finset Classical Matrix Kronecker
--   variable {T ι A : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
--
--   theorem MIPRE.CL.Detyping.complete_failAt_question {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
--       (hne : (Graph.edges E).Nonempty) (P : Bool → T → CLFun (ZMod 2) ι ℓ)
--       (D : Question T ι → Question T ι → A → A → Bool)
--       (S : SyncStrategy (typedGame E hne P D).doubled) (a₀ : A)
--       (x y : Question T ι) (hxy : E x.1 y.1) :
--       (complete E hne P D S a₀).toTensorProductStrategy.undouble.failAt
--         (question E false x) (question E true y) =
--         S.toTensorProductStrategy.undouble.failAt x y
--   ```
--
--   **Formalization Note** `MIPRE.CL.Detyping.complete_failAt_question` is declared in `MIPRE/Foundations/CL/DetypingComplete.lean`, lines 187–207. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/CL/DetypingComplete.lean#L187-L207

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_25.hex_fa.Def_MIPRE_Foundations_CL_DetypingCompleteSupport
import Definitions.hex_6b.hex_a6.Def_MIPRE_Foundations_CL_DetypingComplete

open MIPRE
open MIPRE.CL
open MIPRE.CL.Detyping
open Finset Classical Matrix Kronecker
set_option linter.unusedSectionVars false
variable {T ι A : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
  [Fintype A] [DecidableEq A]

theorem MIPRE.CL.Detyping.complete_failAt_question {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hne : (Graph.edges E).Nonempty) (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (a₀ : A)
    (x y : Question T ι) (hxy : E x.1 y.1) :
    (complete E hne P D S a₀).toTensorProductStrategy.undouble.failAt
      (question E false x) (question E true y) =
      S.toTensorProductStrategy.undouble.failAt x y := by sorry
