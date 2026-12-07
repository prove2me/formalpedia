-- Prove2me | Theorems.hex_86.hex_c8.Thm_CityMYCom_my_flip_hiding
-- name    : CityMYCom.my_flip_hiding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T21:00:37.049557+00:00
-- url     : https://prove2.me/theorems/86c8ffd5-6862-51c3-8da7-48e4ca05fdcc
-- title:
--   Statistically hiding commitments from pseudorandom states
-- statement:
--   Apply the Hhan–Morimae–Yamakawa flavor conversion to the Morimae–Yamakawa commitment of a state generator $k\mapsto\varphi_k\in\mathbb{C}^d$ ($d\ge1$, nonempty key set $K$, unit vectors). Every distinguisher, given as a unitary circuit, has hiding advantage against the converted commitment at most
--   $$\sqrt{2|K|/d}.$$
-- source:
--   Morimae–Yamakawa, Quantum Commitments and Signatures without One-Way Functions, CRYPTO 2022, https://arxiv.org/abs/2112.06369; Hhan–Morimae–Yamakawa, EUROCRYPT 2023, https://eprint.iacr.org/2022/1375

import Mathlib
import Definitions.hex_6a.hex_8f.Def_CityMYCom

namespace CityMYCom

open scoped BigOperators Matrix ComplexOrder
open CityQCom CityPRS

/-- **Statistically hiding commitments from pseudorandom states** (Morimae–Yamakawa commitment
followed by the Hhan–Morimae–Yamakawa flavor conversion). For a valid state generator `G` with
`d ≥ 1` and nonempty key set, every valid unitary-circuit distinguisher `D` against
`flip (myCom G)` has hiding advantage at most `√(2|K|/d)`. -/
theorem my_flip_hiding {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : StateGen K d) (hG : G.IsValid) (D : UDist (Bool × (K ⊕ Fin d))) (hD : D.IsValid) :
    hideAdv (flip (myCom G)) D.effect ≤ Real.sqrt (2 * (Fintype.card K : ℝ) / d) := by
  sorry

end CityMYCom
