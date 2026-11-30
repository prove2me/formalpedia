-- Prove2me | Theorems.hex_d9.hex_dc.Thm_GlobalTheory_classFun_char_scalar
-- name    : GlobalTheory.classFun_char_scalar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:33.425825+00:00
-- url     : https://prove2.me/theorems/d9dcb936-1d90-56b0-958e-2314d41f2cec
-- title:
--   Global Theory: class Fun char scalar
-- statement:
--   The Global Theory construction uses the class Fun char scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassFunctionActsByScalarOnIrrChar.lean#L9-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassFunctionActsByScalarOnIrrChar.lean#L9-L62

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_66.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassFunctionActsByScalarOnIrrChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
open Module
open GlobalTheory

theorem GlobalTheory.classFun_char_scalar {G : Type} [Group G] [Fintype G] (e : MonoidAlgebra ℂ G)
    (he : ∀ x y : G, e.coeff (y * x * y⁻¹) = e.coeff x) (ψ : G → ℂ)
    (hψ : ψ ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ) (x : G) :
    ψ 1 * ∑ g, e.coeff g * ψ (g * x) = (∑ g, e.coeff g * ψ g) * ψ x := by sorry
