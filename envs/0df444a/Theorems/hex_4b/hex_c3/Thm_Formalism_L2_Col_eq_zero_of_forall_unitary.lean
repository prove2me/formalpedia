-- Prove2me | Theorems.hex_4b.hex_c3.Thm_Formalism_L2_Col_eq_zero_of_forall_unitary
-- name    : Formalism.L2.Col.eq_zero_of_forall_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:23:51.267576+00:00
-- url     : https://prove2.me/theorems/4bc3eaea-a6f9-5730-addb-46d4eb329053
-- title:
--   Col: eq zero of forall unitary
-- statement:
--   The Col construction uses the eq zero of forall unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L236-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L236-L257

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

theorem Formalism.L2.Col.eq_zero_of_forall_unitary (N : ι → Matrix (Fin n) (Fin n) ℂ) (hN : ∀ τ, IsUnit (N τ).det)
    (P : MvPolynomial (ι × Fin n × Fin n) ℂ)
    (h : ∀ u : ι → Matrix (Fin n) (Fin n) ℂ, (∀ τ, (u τ)ᴴ * u τ = 1) →
      eval (fun x : ι × Fin n × Fin n => (N x.1 * u x.1) x.2.1 x.2.2) P = 0) : P = 0 := by sorry
