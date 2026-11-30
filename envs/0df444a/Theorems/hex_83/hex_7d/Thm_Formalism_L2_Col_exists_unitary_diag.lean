-- Prove2me | Theorems.hex_83.hex_7d.Thm_Formalism_L2_Col_exists_unitary_diag
-- name    : Formalism.L2.Col.exists_unitary_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:23:57.634703+00:00
-- url     : https://prove2.me/theorems/837d0e5a-79b9-52d7-9bf2-2553e82a25ed
-- title:
--   Col: exists unitary diag
-- statement:
--   The Col construction uses the exists unitary diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L102-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L102-L137

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.exists_unitary_diag (X : Matrix (Fin n) (Fin n) ℂ) (hX : IsUnit X.det) :
    ∃ (u v : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ), uᴴ * u = 1 ∧ vᴴ * v = 1 ∧ X = u * diagonal d * v := by sorry
