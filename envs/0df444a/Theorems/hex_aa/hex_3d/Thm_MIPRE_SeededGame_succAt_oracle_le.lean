-- Prove2me | Theorems.hex_aa.hex_3d.Thm_MIPRE_SeededGame_succAt_oracle_le
-- name    : MIPRE.SeededGame.succAt_oracle_le
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:15:32.664628+00:00
-- url     : https://prove2.me/theorems/aa3d909e-5ae4-40d8-8fd8-53fa6fae080e
-- title:
--   The oracle's joint marginal carries the oracle's acceptance. On the accepted pairs of isolated answers it has at least the mass with which the oracle passes its own game check…
-- statement:
--   A statement of the module `MIPRE.Foundations.OracularTensor` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Soundness of oracularization, for bipartite strategies. Item 2 of blueprint `thm:oracularization` (`lem:oracular-soundness-tensor`), at the level of games and for **arbitrary tensor-product strategies**: a strategy of value at least `1 - ε` for `MIPRE.SeededGame.oracular` yields one of value at least `1 - 24√ε` for the input game, and so `val*` of the oracularization above `1 - ε` puts `val*` of the input at least `1 - 24√ε`. `MIPRE/Foundations/OracularSound.lean` proves the same bound for *synchronous* strategies. That is not the statement a verifier-level consumer can use:…
--
--   **The oracle's joint marginal carries the oracle's acceptance.** On the accepted pairs of
--   isolated answers it has at least the mass with which the oracle passes its own game check at
--   `(oracle, oracle)`.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.SeededGame
--   open Finset Matrix
--   open scoped ComplexOrder MatrixOrder
--   variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
--   variable {A : Type*} [Fintype A] [DecidableEq A] [Inhabited A]
--   variable (S : SeededGame V A)
--   variable {S}
--
--   theorem MIPRE.SeededGame.succAt_oracle_le (N : TensorProductStrategy S.oracular.toGame) (z : V) :
--       N.succAt (Role.oracle, z) (Role.oracle, z)
--         ≤ ∑ o ∈ (S.accPairs z).map singlePairEmb,
--             snorm N.ψ (aOp (oracleView N z OAns.aliceView o.1 * oracleView N z OAns.bobView o.2) :
--               Matrix (Fin N.dA × Fin N.dB) (Fin N.dA × Fin N.dB) ℂ) ^ 2
--   ```
--
--   **Formalization Note** `MIPRE.SeededGame.succAt_oracle_le` is declared in `MIPRE/Foundations/OracularTensor.lean`, lines 505–571. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/OracularTensor.lean#L505-L571

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.IntervalCases
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_74.hex_07.Def_MIPRE_Foundations_OracularGame
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_b0.hex_9e.Def_MIPRE_Foundations_OracularSound
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_0d.hex_25.Def_MIPRE_Foundations_POVMMix
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_74.hex_eb.Def_MIPRE_Foundations_OracularTensor

open MIPRE
open MIPRE.SeededGame
open Finset Matrix
open scoped ComplexOrder MatrixOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {A : Type*} [Fintype A] [DecidableEq A] [Inhabited A]
variable (S : SeededGame V A)
variable {S}
omit [Inhabited A]

theorem MIPRE.SeededGame.succAt_oracle_le (N : TensorProductStrategy S.oracular.toGame) (z : V) :
    N.succAt (Role.oracle, z) (Role.oracle, z)
      ≤ ∑ o ∈ (S.accPairs z).map singlePairEmb,
          snorm N.ψ (aOp (oracleView N z OAns.aliceView o.1 * oracleView N z OAns.bobView o.2) :
            Matrix (Fin N.dA × Fin N.dB) (Fin N.dA × Fin N.dB) ℂ) ^ 2 := by sorry
