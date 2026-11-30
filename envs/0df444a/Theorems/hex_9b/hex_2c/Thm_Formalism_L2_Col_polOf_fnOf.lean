-- Prove2me | Theorems.hex_9b.hex_2c.Thm_Formalism_L2_Col_polOf_fnOf
-- name    : Formalism.L2.Col.polOf_fnOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:44:14.410316+00:00
-- url     : https://prove2.me/theorems/9b2cf030-0c62-56bd-99d2-6e742a27bfb2
-- title:
--   Col: pol Of fn Of
-- statement:
--   The Col construction uses the pol Of fn Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L351-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L351-L355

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

theorem Formalism.L2.Col.polOf_fnOf (G : ι → Matrix (Fin n) (Fin n) ℂ) (sh : ι → ℤ) (o : Frames G) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    polOf G sh o (fnOf G sh (fun τ => (o.1 τ)⁻¹) P) = P := by sorry
