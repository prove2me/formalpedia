-- Prove2me | Theorems.hex_62.hex_8d.Thm_CityQCom_flavor_hiding
-- name    : CityQCom.flavor_hiding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T20:20:48.816119+00:00
-- url     : https://prove2.me/theorems/628dfad2-e2f5-5fd4-95d0-3c4fddaa2a74
-- title:
--   Flavor conversion: honest binding of $S$ implies hiding of $\mathrm{flip}(S)$
-- statement:
--   Let $S=(\psi_0,\psi_1)$ be a quantum bit commitment in canonical form on $C\otimes R$ (unit vectors), and let $\mathrm{flip}(S)$ be its flavor conversion: commitment register $\mathbb{C}^2\otimes R$, reveal register $C$, states $\psi'_b=(|0\rangle|\psi_0\rangle+(-1)^b|1\rangle|\psi_1\rangle)/\sqrt2$.
--
--   Let $D$ be any distinguisher for $\mathrm{flip}(S)$ given as a unitary circuit: an auxiliary unit vector $\tau$, a unitary $W$ on $(\mathbb{C}^2\otimes R)\otimes Z$ and a projector $P$; it implements the effect $E_D=\langle\tau|W^\dagger PW|\tau\rangle$. Let $\mathrm{bindOfDist}(D)$ be the fixed honest-binding attack on $S$ with auxiliary state $|0\rangle|\tau\rangle$ and unitary $X_q(1-2W^\dagger PW)$. Then $\mathrm{bindOfDist}(D)$ is a valid attack (unit auxiliary state, unitary) and
--
--   $$\mathrm{hide}_{\mathrm{flip}(S)}(E_D)^2\;\le\;\mathrm{bind}_S(\mathrm{bindOfDist}(D)),$$
--
--   where $\mathrm{hide}_{S'}(E)=|\operatorname{tr}(E\rho'_0)-\operatorname{tr}(E\rho'_1)|$ and $\mathrm{bind}_S(U,\tau)=\|(|\psi_1\rangle\langle\psi_1|\otimes1)(1_C\otimes U)|\psi_0\rangle|\tau\rangle\|^2$.
--
--   This is the "binding ⇒ hiding" half of the flavor conversion of Hhan, Morimae and Yamakawa: computational (resp. statistical) honest binding of $S$ gives computational (resp. statistical) hiding of $\mathrm{flip}(S)$.
-- source:
--   Hhan–Morimae–Yamakawa, From the Hardness of Detecting Superpositions to Cryptography, EUROCRYPT 2023, https://eprint.iacr.org/2022/1375 (flavor conversion of canonical quantum bit commitments); Yan, ASIACRYPT 2022, https://eprint.iacr.org/2020/1488

import Mathlib
import Definitions.hex_34.hex_62.Def_CityQCom

namespace CityQCom

open scoped BigOperators Matrix ComplexOrder

/-- **Flavor conversion, binding ⇒ hiding** (Hhan–Morimae–Yamakawa, EUROCRYPT 2023, flavor
conversion; Yan, ASIACRYPT 2022). For every valid canonical commitment `S` and every
distinguisher `D` for the converted commitment `flip S` given as a unitary circuit, the fixed
reduction `bindOfDist D` is a valid honest-binding attack on `S`, and the square of
`D`'s hiding advantage against `flip S` is at most its binding advantage against `S`. -/
theorem flavor_hiding {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (S : Commitment C R) (hS : S.IsValid) (D : UDist (Bool × R)) (hD : D.IsValid) :
    (bindOfDist D).IsValid ∧ hideAdv (flip S) D.effect ^ 2 ≤ bindAdv S (bindOfDist D) := by
  sorry

end CityQCom
