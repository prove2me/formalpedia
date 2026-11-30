-- Prove2me | Theorems.hex_75.hex_19.Thm_MIPRE_QLD_wTilde_eq
-- name    : MIPRE.QLD.wTilde_eq
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:46:13.404974+00:00
-- url     : https://prove2.me/theorems/7519112f-2ea0-43aa-99f1-6d32a63b9968
-- title:
--   The observable factorizes as a signed sum of the pair measurement tensor a Weyl operator: W~^e(u) = pvmObs S ((-1)^{cdPhase}) (x) w (e
-- statement:
--   A statement of the module `MIPRE.Background.QLD.ExactPauli` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Exact Pauli observables from a simultaneous pair measurement. Blueprint `lem:qld-exact-paulis`, the part of it that is **exact**: given a projective measurement `S` whose outcomes are *pairs* `(g_X, g_Z)` and a map `cd` sending an outcome to a vector of `F_q^n`, the appendix builds binary observables on the enlarged space `dA (x) (C^q)^{(x) n}` which satisfy the generalized Pauli relations with no error term at all. This file is that construction and those relations. Nothing here is approximate, and nothing here mentions the game: every statement is an identity between matrices, with `IsPVM…
--
--   **The observable factorizes** as a signed sum of the pair measurement tensor a Weyl operator:
--   `W~^e(u) = pvmObs S ((-1)^{cdPhase}) (x) w (e . u)`.
--
--   The proof runs the appendix's displayed calculation backwards. Expanding `w (e . u)` in its own
--   spectral projectors (`eq_sum_proj`, which needs no group law) and grouping the eigenvalue patterns
--   by their pairing with `u` turns the right-hand side into a double sum over outcomes `p` and
--   syndromes `a`; the left-hand side is the same double sum after the substitution
--   `a |→ cd(pi p) . u + a`, which for each fixed `p` is a bijection of `F_q`.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.QLD
--   open Finset Matrix MIPRE MIPRE.Weyl
--   open scoped Kronecker ComplexOrder MatrixOrder
--   variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
--   variable {n : Type*} [Fintype n] [DecidableEq n]
--   variable {G : Type*} [Fintype G] [DecidableEq G]
--   variable {dA : Type*} [Fintype dA] [DecidableEq dA]
--   variable (S : G × G → Matrix dA dA ℂ) (pi : G × G → G) (cd : G → (n → F))
--
--   theorem MIPRE.QLD.wTilde_eq (e : F) (u : n → F) :
--       wTilde S pi cd w e u = pvmObs S (fun p => sgn (cdPhase pi cd e u p)) ⊗ₖ w (e • u)
--   ```
--
--   **Formalization Note** `MIPRE.QLD.wTilde_eq` is declared in `MIPRE/Background/QLD/ExactPauli.lean`, lines 182–227. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/QLD/ExactPauli.lean#L182-L227; blueprint lem:qld-exact-paulis

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.IntervalCases
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_46.hex_b2.Def_MIPRE_Background_QLD_ExactPauli

open MIPRE
open MIPRE.QLD
open Finset Matrix MIPRE MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {dA : Type*} [Fintype dA] [DecidableEq dA]
variable (S : G × G → Matrix dA dA ℂ) (pi : G × G → G) (cd : G → (n → F))
  (w : (n → F) → Matrix (n → F) (n → F) ℂ)

theorem MIPRE.QLD.wTilde_eq (e : F) (u : n → F) :
    wTilde S pi cd w e u = pvmObs S (fun p => sgn (cdPhase pi cd e u p)) ⊗ₖ w (e • u) := by sorry
