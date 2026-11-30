-- Prove2me | Theorems.hex_9a.hex_de.Thm_CxH24_transport_first_on_wider_register
-- name    : CxH24.transport_first_on_wider_register
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:19:37.541012+00:00
-- url     : https://prove2.me/theorems/9adef2f1-81b0-5a04-ad05-4302eb058d76
-- title:
--   The first alternating rank-two circuit on a wider register
-- statement:
--   For any number of additional rows, extend the thirteen-step circuit for the first alternating rank-two residual to a wider single-role register. A basis embedding for a positive residual can be used when its weights modulo four and pairings match the published first alternating plane. On the first two rows the resulting matrix is exactly the product of the corresponding two-row kernels over the columns. On the other rows it acts as the identity. The circuit has exactly one charged child of width two and introduces no role-mixing gate. The statement concerns a chosen coordinate block, as used when adapting a rank-two residual to an ambient frame.
-- source:
--   Swapnil Jain, round-eight complex construction, pinned commit 5868dc701a9bec375c9dc5391d992ab3b8c35f3f, § Round 8, https://github.com/Swapnil-jain/integer-mult-kappa/blob/5868dc701a9bec375c9dc5391d992ab3b8c35f3f/README.md#L43-L69. The first alternating plane is described in Prove2Me theorem c132763d-34ab-4bbb-8b4c-2f60107abd02.

import Definitions.hex_1b.hex_f0.Def_IntMul_Kappa_R8_AlternatingTransport
open Matrix IntMul.Kappa.R6.Cx P8Lift Butterfly
open CxGaussSigned CxPlaneReuse CxPlaneFourier

theorem CxH24.transport_first_on_wider_register (m : ℕ) :
    ∃ l : List (HStep Unit (2 + m)), l.length = 13 ∧ l.filterMap HStep.width = [2] ∧
      (∀ G : Matrix Unit Unit ℂ, HStep.gate G ∉ l) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ)
        (L : Vector 2 →ₗ[Bit] Vector n)
        (_weights : ∀ z, rawWeight L z % 4 = rawWeight CxH24.firstPlane z % 4)
        (_pairing : ∀ z w, gram L z w = gram CxH24.firstPlane z w)
        (x y : Addr (2 + m) κ),
        denListH chEx l ((), x) ((), y) =
          if (∀ i : Fin m, ∀ c : κ, x (Fin.natAdd 2 i, c) = y (Fin.natAdd 2 i, c)) then
            ∏ c, modelKernel L
              (coords (x (Fin.castAdd m (0 : Fin 2), c)) (x (Fin.castAdd m (1 : Fin 2), c)))
              (coords (y (Fin.castAdd m (0 : Fin 2), c)) (y (Fin.castAdd m (1 : Fin 2), c)))
          else 0 := by sorry
