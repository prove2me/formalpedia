-- Prove2me | Theorems.hex_cd.hex_68.Thm_MIPRE_CL_Detyping_Program_route_marginal_late
-- name    : MIPRE.CL.Detyping.Program.route_marginal_late
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T02:09:45.949013+00:00
-- url     : https://prove2.me/theorems/cd688771-f0f2-4303-b057-d84e11f08058
-- title:
--   Lemma route_marginal_late of the MIP* = RE formalization
-- statement:
--   A statement of the module `MIPRE.Foundations.CL.DetypingProgBranches` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). # Correct query branches of the executable detyping router
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.CL
--   open MIPRE.CL.Detyping
--   open MIPRE.CL.Detyping.Program
--   open MIPRE.Cost MIPRE.Cost.PolyTimeFun
--   variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
--   variable (E : T → T → Prop) [DecidableRel E]
--
--   theorem MIPRE.CL.Detyping.Program.route_marginal_late (n : ℕ) (w : Player) (j : ℕ) (z : BitStr) (hj : 2 < j) :
--       route E (encode (n, Sampler.Query.marginal w j z)) =
--         match select E w.toBool (graphOfBits z) with
--         | none => directResult (graphBits ((Graph.presentation E w.toBool).eval (graphOfBits z)) ++
--             pad false (content (graphDim T) z))
--         | some t => callResult
--             (encode (n, TypedSampler.Query.atType t
--               (Sampler.Query.marginal w (j - 2) (content (graphDim T) z))))
--             (withPrefix (graphBits ((Graph.presentation E w.toBool).eval (graphOfBits z))))
--   ```
--
--   **Formalization Note** `MIPRE.CL.Detyping.Program.route_marginal_late` is declared in `MIPRE/Foundations/CL/DetypingProgBranches.lean`, lines 59–79. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/CL/DetypingProgBranches.lean#L59-L79

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall
import Definitions.hex_23.hex_73.Def_MIPRE_Foundations_CL_DetypingProgRoute

open MIPRE
open MIPRE.CL
open MIPRE.CL.Detyping
open MIPRE.CL.Detyping.Program
open MIPRE.Cost MIPRE.Cost.PolyTimeFun
variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
variable (E : T → T → Prop) [DecidableRel E]

theorem MIPRE.CL.Detyping.Program.route_marginal_late (n : ℕ) (w : Player) (j : ℕ) (z : BitStr) (hj : 2 < j) :
    route E (encode (n, Sampler.Query.marginal w j z)) =
      match select E w.toBool (graphOfBits z) with
      | none => directResult (graphBits ((Graph.presentation E w.toBool).eval (graphOfBits z)) ++
          pad false (content (graphDim T) z))
      | some t => callResult
          (encode (n, TypedSampler.Query.atType t
            (Sampler.Query.marginal w (j - 2) (content (graphDim T) z))))
          (withPrefix (graphBits ((Graph.presentation E w.toBool).eval (graphOfBits z)))) := by sorry
