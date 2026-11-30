-- Prove2me | Theorems.hex_b1.hex_91.Thm_Formalism_L2_Col_exists_spectral
-- name    : Formalism.L2.Col.exists_spectral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:45:57.537503+00:00
-- url     : https://prove2.me/theorems/b191939b-534c-546f-89d8-b5bce8205ff0
-- title:
--   Col: exists spectral
-- statement:
--   The Col construction uses the exists spectral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L83-L100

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

theorem Formalism.L2.Col.exists_spectral (X : Matrix (Fin n) (Fin n) ℂ) (hX : IsUnit X.det) :
    ∃ (V : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ (∀ i, 0 < l i) ∧
      Xᴴ * X = V * diagonal (fun i => ((l i : ℝ) : ℂ)) * Vᴴ := by sorry
