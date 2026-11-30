-- Prove2me | Theorems.hex_6f.hex_39.Thm_OAI_SingleFold_Packed_bits_testBit
-- name    : OAI.SingleFold.Packed.bits_testBit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:27:07.585902+00:00
-- url     : https://prove2.me/theorems/6f3994b3-b7c3-42cf-9304-cdacef38c5c9
-- title:
--   Binary digit domination in terms of set bits
-- statement:
--   Write $x\preceq y$ if every binary digit of $x$ is at most the corresponding binary digit of $y$. Then
--   $$
--   x\preceq y\iff\bigl(\forall i:\ \text{bit }i\text{ of }x\text{ is }1\implies\text{bit }i\text{ of }y\text{ is }1\bigr).
--   $$
--
--   Domination is thus inclusion of the sets of binary positions. This form is convenient for combining bit masks.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/Packed.lean#L12-L24

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power
import Definitions.hex_ae.hex_40.Def_OAI_NumberTheory_SingleFold_Binary
import Definitions.hex_6a.hex_8d.Def_OAI_NumberTheory_SingleFold_Packed

open OAI OAI.SingleFold OAI.SingleFold.Packed

theorem OAI.SingleFold.Packed.bits_testBit (x y : ℕ) : Bits x y ↔ ∀ i, x.testBit i=true → y.testBit i=true := by sorry
