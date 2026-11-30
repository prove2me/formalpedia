-- Prove2me | Theorems.hex_58.hex_6a.Thm_MIPRE_Pipeline_PDom_ofPoweredCall
-- name    : MIPRE.Pipeline.PDom.ofPoweredCall
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T00:25:59.32189+00:00
-- url     : https://prove2.me/theorems/586abc5d-dafa-43ca-9f82-47d95b6f1bcb
-- title:
--   A run of a program whose coefficient is already powered, B ≤ (c₀ (W + 1)^{m₀})^{K + 1}, at degree e' (K + 1), on an input of size below the unpowered monomial c₁ (W +…
-- statement:
--   A statement of the module `MIPRE.Foundations.Pipeline.PowDom` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Domination by a power of a monomial. The time bounds of the answer-reduced verifier (`thm:answer-reduction`) have the shape `(c (W + 1)^m X^e)^{K + 1}`: `W` a number dominating the parameters at index `n`, `X = |d| + 1` the size of the input and `K = μ` the input sampler's degree. It is the shape of the contract's `outBound bound λ μ σ n = P(L + σ)^{μ + 1}` at degree `d (μ + 1)`: one call to a sampler of coefficient `B ≤ W` and degree `K` on a query of size below `c (W + 1)^m X^e` costs `B (c (W + 1)^m X^e)^K`, which is of this shape (`ofCall`), and so is any fixed polynomial of such a cost…
--
--   **A run of a program whose coefficient is already powered**, `B ≤ (c₀ (W + 1)^{m₀})^{K + 1}`,
--   at degree `e' (K + 1)`, on an input of size below the unpowered monomial `c₁ (W + 1)^{m₁} X^{e₁}`.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Pipeline
--   open MIPRE.Cost
--   variable {W X K : ℕ}
--
--   theorem MIPRE.Pipeline.PDom.ofPoweredCall {B q t c₀ m₀ c₁ m₁ e₁ e' : ℕ} (hB : B ≤ (c₀ * (W + 1) ^ m₀) ^ (K + 1))
--       (hq : q ≤ c₁ * (W + 1) ^ m₁ * X ^ e₁) (ht : t ≤ B * q ^ (e' * (K + 1))) :
--       PDom W X K (c₀ * c₁ ^ e') (m₀ + m₁ * e') (e₁ * e') t
--   ```
--
--   **Formalization Note** `MIPRE.Pipeline.PDom.ofPoweredCall` is declared in `MIPRE/Foundations/Pipeline/PowDom.lean`, lines 179–194. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Pipeline/PowDom.lean#L179-L194

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_fb.hex_6d.Def_MIPRE_Foundations_Repeat_Dom
import Definitions.hex_56.hex_65.Def_MIPRE_Foundations_Pipeline_PowDom

open MIPRE
open MIPRE.Pipeline
open MIPRE.Cost
variable {W X K : ℕ}

theorem MIPRE.Pipeline.PDom.ofPoweredCall {B q t c₀ m₀ c₁ m₁ e₁ e' : ℕ} (hB : B ≤ (c₀ * (W + 1) ^ m₀) ^ (K + 1))
    (hq : q ≤ c₁ * (W + 1) ^ m₁ * X ^ e₁) (ht : t ≤ B * q ^ (e' * (K + 1))) :
    PDom W X K (c₀ * c₁ ^ e') (m₀ + m₁ * e') (e₁ * e') t := by sorry
