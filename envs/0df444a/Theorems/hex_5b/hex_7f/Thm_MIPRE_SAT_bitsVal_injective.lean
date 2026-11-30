-- Prove2me | Theorems.hex_5b.hex_7f.Thm_MIPRE_SAT_bitsVal_injective
-- name    : MIPRE.SAT.bitsVal_injective
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T00:26:02.666833+00:00
-- url     : https://prove2.me/theorems/5b7f7daf-e608-4a0a-9b44-8c8951cc4036
-- title:
--   Equal-length bit strings with equal values are equal
-- statement:
--   A statement of the module `MIPRE.Foundations.SAT.FmlLib` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Formulas on bit vectors. The vocabulary in which the describer of the succinct Cook–Levin theorem is written (`planning/succinct-cook-levin.md`, S3): a *field* is a list of formulas read as a binary number, least significant bit first (`Fml.val`); the fields of an index are slices of the input bits (`Fml.field`); and the tests on fields are conjunctions and disjunctions (`andList`, `orList`), equality with a constant or another field (`eqConst`, `eqFields`), comparison (`ltConst`, `ltFields`), addition of a constant with its carry (`addBits`, `addConstRel`), subtraction of a constant by the…
--
--   Equal-length bit strings with equal values are equal.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.SAT
--   open MIPRE.Cost
--
--   theorem MIPRE.SAT.bitsVal_injective : ∀ {l₁ l₂ : BitStr}, l₁.length = l₂.length → bitsVal l₁ = bitsVal l₂ →
--       l₁ = l₂
--   ```
--
--   **Formalization Note** `MIPRE.SAT.bitsVal_injective` is declared in `MIPRE/Foundations/SAT/FmlLib.lean`, lines 51–61. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/SAT/FmlLib.lean#L51-L61

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib

open MIPRE
open MIPRE.SAT
open MIPRE.Cost

theorem MIPRE.SAT.bitsVal_injective : ∀ {l₁ l₂ : BitStr}, l₁.length = l₂.length → bitsVal l₁ = bitsVal l₂ →
    l₁ = l₂ := by sorry
