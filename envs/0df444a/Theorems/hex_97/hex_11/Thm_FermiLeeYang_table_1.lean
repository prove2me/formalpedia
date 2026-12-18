-- Prove2me | Theorems.hex_97.hex_11.Thm_FermiLeeYang_table_1
-- name    : FermiLeeYang.table_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:04.539853+00:00
-- url     : https://prove2.me/theorems/9711a23e-fa50-5361-9fcb-9688ad2399f7
-- title:
--   Table 1 — the three fermionic Lee-Yang interactions compress on the encoded subspace to $-Z_iZ_j$, $-(Z_iZ_j\pm X_iX_j\pm Y_iY_j)$, $-(Z_iZ_j\mp X_iX_j\pm Y_iY_j)$
-- statement:
--   Let $i\ne j$ be two qubits, each encoded in two modes $(\cdot,\uparrow),(\cdot,\downarrow)$ as in (17), and $P$ the projector onto the encoded subspace. Up to a real multiple of $P$: (row 1) with $v=(i,\uparrow)$, $w=(j,\uparrow)$, $P[-2(q^+_{v,w}q^-_{v,w}+q^-_{v,w}q^+_{v,w})]P=P(-Z_iZ_j)P+cP$; (row 2) for each sign $\pm$, with $a^\dagger(v)=(a^\dagger_{i\uparrow}\pm a^\dagger_{j\uparrow})/\sqrt2$, $a^\dagger(w)=(a^\dagger_{i\downarrow}+a^\dagger_{j\downarrow})/\sqrt2$, $P[-4(q^+_{v,w}q^-_{v,w}+q^-_{v,w}q^+_{v,w})]P=P[-(Z_iZ_j\pm X_iX_j\pm Y_iY_j)]P+cP$; (row 3) for each sign $\pm$, with $v=(i,\uparrow)$, $w=(j,\uparrow)$, $v'=(i,\downarrow)$, $w'=(j,\downarrow)$, $P[-4(q^+_{v,w}q^\pm_{v',w'}+q^\mp_{v',w'}q^-_{v,w})]P=P[-(Z_iZ_j\mp X_iX_j\pm Y_iY_j)]P+cP$.
--
--   Differences from the source:
--   - reading: 'restriction to the encoded subspace' (the table lists no constants) → compression P T P equal to P R P + c P for some real c; reason: p. 6: the encoding holds 'up to an additive constant' (the field 'up to an additive constant', H_s 'up to an additive constant'); single-mode terms leave the encoded subspace, so restriction means compression
--   - reading: qubits i, j of the table → two distinct qubits i ≠ j; reason: the table describes a two-qubit coupling
--   - encoding: signs ± (rows 2 and 3) → σ ∈ ℂ with σ = 1 ∨ σ = −1, correlated as printed; reason: the two sign choices of each row
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Table 1 (Lee-Yang interactions restricted to the encoded subspace), p. 7

import Definitions.hex_c6.hex_99.Def_FermiLeeYang_SpinEncoding
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Table 1.** On the two-mode encoded subspace (every site empty or doubly occupied; projector
`P_enc`) and for two distinct qubits `i ≠ j`, the three Lee-Yang interactions of Table 1 compress, up
to additive constants, to: row 1, `−2(q⁺_{v,w}q⁻_{v,w} + q⁻_{v,w}q⁺_{v,w})` with `v = (i,↑)`,
`w = (j,↑)` ↦ `−Z_iZ_j`; row 2, `−4(q⁺_{v,w}q⁻_{v,w} + q⁻_{v,w}q⁺_{v,w})` with
`a†(v) = (a†_{i↑} ± a†_{j↑})/√2`, `a†(w) = (a†_{i↓} + a†_{j↓})/√2` ↦ `−(Z_iZ_j ± X_iX_j ± Y_iY_j)`;
row 3, `−4(q⁺_{v,w}q^±_{v′,w′} + q^∓_{v′,w′}q⁻_{v,w})` with `v = (i,↑)`, `w = (j,↑)`, `v′ = (i,↓)`,
`w′ = (j,↓)` ↦ `−(Z_iZ_j ∓ X_iX_j ± Y_iY_j)`; `Z, X, Y` are the encoded Paulis (17)
(arXiv:2609.23942v2, Table 1, p. 7). -/
theorem table_1 {n N : ℕ} (e : Fin n × Fin 2 ≃ Fin N) (i j : Fin n) (hij : i ≠ j) :
    (∃ c : ℝ,
      encProj e * ((-2 : ℂ) • (qop 1 (basisVec (e (i, 0))) (basisVec (e (j, 0))) *
          qop (-1) (basisVec (e (i, 0))) (basisVec (e (j, 0))) +
        qop (-1) (basisVec (e (i, 0))) (basisVec (e (j, 0))) *
          qop 1 (basisVec (e (i, 0))) (basisVec (e (j, 0))))) * encProj e =
      encProj e * (-(encZ e i * encZ e j)) * encProj e + (c : ℂ) • encProj e) ∧
    (∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
      ∃ c : ℝ,
        encProj e * ((-4 : ℂ) •
          (qop 1 (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0))))
              (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + basisVec (e (j, 1)))) *
            qop (-1) (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0))))
              (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + basisVec (e (j, 1)))) +
          qop (-1) (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0))))
              (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + basisVec (e (j, 1)))) *
            qop 1 (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0))))
              (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + basisVec (e (j, 1)))))) * encProj e =
        encProj e * (-(encZ e i * encZ e j + σ • (encX e i * encX e j) + σ • (encY e i * encY e j))) *
            encProj e + (c : ℂ) • encProj e) ∧
    (∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
      ∃ c : ℝ,
        encProj e * ((-4 : ℂ) •
          (qop 1 (basisVec (e (i, 0))) (basisVec (e (j, 0))) *
              qop σ (basisVec (e (i, 1))) (basisVec (e (j, 1))) +
            qop (-σ) (basisVec (e (i, 1))) (basisVec (e (j, 1))) *
              qop (-1) (basisVec (e (i, 0))) (basisVec (e (j, 0))))) * encProj e =
        encProj e * (-(encZ e i * encZ e j - σ • (encX e i * encX e j) + σ • (encY e i * encY e j))) *
            encProj e + (c : ℂ) • encProj e) := by sorry

end FermiLeeYang
