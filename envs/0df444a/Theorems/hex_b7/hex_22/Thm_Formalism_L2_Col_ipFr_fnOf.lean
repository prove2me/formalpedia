-- Prove2me | Theorems.hex_b7.hex_22.Thm_Formalism_L2_Col_ipFr_fnOf
-- name    : Formalism.L2.Col.ipFr_fnOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:20:12.113069+00:00
-- url     : https://prove2.me/theorems/b722978c-ab03-4189-852d-43b11dc9c491
-- title:
--   Col: ip Fr fn Of
-- statement:
--   The Col construction uses the ip Fr fn Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L648-L670
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L648-L670

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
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
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.ipFr_fnOf (G : ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight n) (o o' : Frames G)
    (ho : ∀ τ, (o.1 τ)ᴴ * G τ * o.1 τ = 1) (ho' : ∀ τ, (o'.1 τ)ᴴ * G τ * o'.1 τ = 1)
    (P Q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    ipFr G lam o (fnOf G (shiftOf lam) (fun τ => (o'.1 τ)⁻¹) P) (fnOf G (shiftOf lam) (fun τ => (o'.1 τ)⁻¹) Q) =
      nfAll lam Q P := by sorry
