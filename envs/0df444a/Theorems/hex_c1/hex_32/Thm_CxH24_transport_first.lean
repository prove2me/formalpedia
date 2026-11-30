-- Prove2me | Theorems.hex_c1.hex_32.Thm_CxH24_transport_first
-- name    : CxH24.transport_first
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:40:51.014693+00:00
-- url     : https://prove2.me/theorems/c132763d-34ab-4bbb-8b4c-2f60107abd02
-- title:
--   Transport the first round-eight alternating residual kernel
-- statement:
--   Let $L\colon\mathbb F_2^2\to\mathbb F_2^n$ be a binary residual map. Suppose its Hamming weights modulo four and its Gram pairing agree with those of the first alternating plane in the round-eight construction. Write $K_L$ for the normalized Fourier kernel determined by those weights and pairings. For any finite column type and two addresses $x,y$, the entry of the fixed thirteen-step program is
--
--   $$
--   \prod_c K_L\bigl((x_{0,c},x_{1,c}),(y_{0,c},y_{1,c})\bigr).
--   $$
--
--   This gives the columnwise transport in residual basis coordinates for the first alternating change in the round-eight network.
-- source:
--   First alternating residual from Swapnil Jain, integer-mult-kappa, commit 5868dc701a9bec375c9dc5391d992ab3b8c35f3f, README lines 43–69, https://github.com/Swapnil-jain/integer-mult-kappa/blob/5868dc701a9bec375c9dc5391d992ab3b8c35f3f/README.md#L43-L69. Lean transport proof from the Prove2Me round-eight trial.

import Definitions.hex_1b.hex_f0.Def_IntMul_Kappa_R8_AlternatingTransport
open Complex CxGaussSigned CxPlaneFourier CxPlaneReuse CxAlternatingPlane CxH24
open IntMul.Kappa.R6.Cx P8Lift Butterfly Matrix

theorem CxH24.transport_first {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (L : CxGaussSigned.Vector 2 →ₗ[Bit] CxGaussSigned.Vector n)
    (weights : ∀ z, rawWeight L z % 4 = rawWeight firstPlane z % 4)
    (pairing : ∀ z w, gram L z w = gram firstPlane z w) (x y : Addr 2 κ) :
    denListH chEx firstSteps ((),x) ((),y) =
      ∏ c, modelKernel L (coords (x (0,c)) (x (1,c))) (coords (y (0,c)) (y (1,c))) := by sorry
