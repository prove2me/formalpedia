-- Prove2me | Theorems.hex_88.hex_f4.Thm_CityMYCom_my_valid_hiding
-- name    : CityMYCom.my_valid_hiding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T21:00:34.429824+00:00
-- url     : https://prove2.me/theorems/88f4d4b2-d7b0-5004-a589-876c25562def
-- title:
--   Hiding of the Morimae–Yamakawa commitment equals single-copy pseudorandomness
-- statement:
--   For a state generator $k\mapsto\varphi_k\in\mathbb{C}^d$ ($d\ge1$, nonempty key set $K$, unit vectors), the Morimae–Yamakawa commitment $\psi_0=|K|^{-1/2}\sum_k|\varphi_k\rangle|k\rangle$, $\psi_1=d^{-1/2}\sum_i|i\rangle|i\rangle$ is a valid canonical commitment. For every operator $E$ on the commitment register,
--   $$\bigl|\operatorname{tr}(E\rho_0)-\operatorname{tr}(E\rho_1)\bigr|=\Bigl|\mathbb{E}_k\langle\varphi_k|E|\varphi_k\rangle-\operatorname{tr}(E\,\mathrm{haar}_1)\Bigr|,$$
--   the one-copy PRS advantage of $E$, where $\mathrm{haar}_1=1/d$. So the commitment is computationally hiding when the generator is a single-copy PRS.
-- source:
--   Morimae–Yamakawa, Quantum Commitments and Signatures without One-Way Functions, CRYPTO 2022, https://arxiv.org/abs/2112.06369

import Mathlib
import Definitions.hex_6a.hex_8f.Def_CityMYCom

namespace CityMYCom

open scoped BigOperators Matrix ComplexOrder
open CityQCom CityPRS

/-- **Hiding of the Morimae–Yamakawa commitment is single-copy pseudorandomness**
(Morimae–Yamakawa, CRYPTO 2022). For a valid state generator `G` with `d ≥ 1` and nonempty key
set, `myCom G` is a valid canonical commitment and, for every distinguisher `E` on the
commitment register, its hiding advantage equals the one-copy PRS advantage of `E`. -/
theorem my_valid_hiding {K : Type} [Fintype K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : StateGen K d) (hG : G.IsValid) (E : Matrix (Fin d) (Fin d) ℂ) :
    (myCom G).IsValid ∧ hideAdv (myCom G) E = prsAdv G 1 (liftOne E) := by
  sorry

end CityMYCom
