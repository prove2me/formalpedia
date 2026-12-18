-- Prove2me | Theorems.hex_af.hex_62.Thm_GongMSD_cs_transversality_eq67
-- name    : GongMSD.cs_transversality_eq67
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:14.312662+00:00
-- url     : https://prove2.me/theorems/af62f82b-eaf4-5637-b7fe-0a4fe315fb0b
-- title:
--   CS transversality condition (Eq. (67)) — transversal $CS$ on binarized $\mathbb F_4$ codes is logical $CS^{\otimes k}$ iff three-orthogonality
-- statement:
--   Let $\omega^2=\omega+1$ in $\mathbb F_4$, $G$ an $\mathbb F_4$-matrix with rows $g_1,\dots,g_m$, the first $k\le m$ logical. Binarize in the self-dual basis $(\omega,\omega^2)$ and give row $a$ the variables $z_a=x_a\omega+y_a\omega^2$. Let $P(z)\in\mathbb Z_4$ be the exponent of physical transversal $CS$ (on the two qubits of every physical qudit) on $|\sum_az_ag_a\rangle$: $P=\sum_i\mathrm{tr}(f_i\omega)\,\mathrm{tr}(f_i\omega^2)$, $f=\sum_az_ag_a$. Then (1) the non-Clifford part of $P$ acts only on the logical wires (some $v$ depending only on $(x_a,y_a)_{a\le k}$ has $P-v$ a diagonal-Clifford exponent) iff $\sum_ig_{ai}g_{bi}g_{ci}=0$ for all $a,b,c$ not all logical (App. A.1); and (2) physical $CS$ implements logical $\bigotimes_{a\le k}CS(x_a,y_a)$ up to Clifford corrections ($P-\sum_{a\le k}x_ay_a$ diagonal-Clifford mod 4) iff Eq. (67): $\sum_{i=1}^ng_{ai}g_{bi}g_{ci}=1$ if $1\le a=b=c\le k$ and $0$ otherwise.
--
--   Differences from the source:
--   - reading: "physical CS implements logical CS" → the $m$-wire phase exponent equals the logical $CS$ exponent plus a diagonal-Clifford exponent in all $2m$ variables; reason: App. A.1 / Sec. 4.1 / [CH17]: Clifford corrections are allowed between any wires because the encoder is controlled
--   - reading: "we can more compactly write the condition as (116)" → an equivalence (iff) between disjoint logical $CS$ up to Cliffords and Eq. (67); reason: App. A.1 derives the condition as necessary and sufficient coefficient by coefficient
--   - generalization: $G$ an X-generator matrix of a protocol → any $\mathbb F_4$-matrix $G$, any column set, any $k\le m$; reason: the derivation in App. A uses only the phase exponent, not full rank; specializes to X-generator matrices
--   - encoding: $\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$ → every $\omega\in$ `GaloisField 2 2` with $\omega^2=\omega+1$; reason: the two roots are conjugate; the paper's $\omega$ is one of them
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, CS transversality condition (Eq. (67), Sec. 4.5; proof App. A), p. 32

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **CS transversality condition** (arXiv:2608.09727v1, Eq. (67), Sec. 4.5, p. 32; proof App. A,
pp. 56-60). For an `F_4` matrix `G` with `k` logical rows, binarized in the self-dual basis
`(ω, ω²)`, let `P` be the exponent (mod 4) of transversal `CS` on `|Σ_a z_a g_a⟩`,
`z_a = x_a ω + y_a ω²`, over all `m` wires. (1) The non-Clifford part of `P` acts only on the
logical wires iff `Σ_i g_{ai} g_{bi} g_{ci} = 0` for all `a, b, c` not all logical (App. A.1).
(2) Transversal `CS` implements `⊗_{a<k} CS(x_a, y_a)` up to Clifford corrections iff Eq. (67). -/
theorem cs_transversality_eq67 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (G : Fin m → ι → BinField 2) (k : ℕ) (hk : k ≤ m) :
    (NonCliffordOnLogical 4 (csExponent ω G) (fun j : Fin m × Fin 2 => j.1.val < k) ↔
        ∀ a b c : Fin m, ¬ (a.val < k ∧ b.val < k ∧ c.val < k) →
          ∑ i, G a i * G b i * G c i = 0) ∧
      (ImplementsUpToClifford 4 (csExponent ω G)
          (fun w => ∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) ↔
        ThreeOrth G k) := by sorry

end GongMSD
