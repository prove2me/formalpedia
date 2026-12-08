-- Prove2me | Theorems.hex_93.hex_7d.Thm_FermionicQC_eq_31_34
-- name    : FermionicQC.eq_31_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:10.226478+00:00
-- url     : https://prove2.me/theorems/937d7d86-f4cb-52ec-a6f1-94d946fc4dc5
-- title:
--   Sec. 8, Eqs. (31)-(34) (p. 14) — Eqs. (31)-(34): relations of Bₖ and Aⱼₖ
-- statement:
--   On $m\ge1$ LFMs, $B_k=-ic_{2k}c_{2k+1}$ and $A_{jk}=-ic_{2j}c_{2k}$ ($j\ne k$) satisfy $B_k^\dagger=B_k$, $A_{jk}^\dagger=A_{jk}$, $B_k^2=1$, $A_{jk}^2=1$, $A_{kj}=-A_{jk}$ (31); $B_kB_l=B_lB_k$, $A_{jk}B_l=(-1)^{\delta_{jl}+\delta_{kl}}B_lA_{jk}$, $A_{jk}A_{ls}=(-1)^{\delta_{jl}+\delta_{js}+\delta_{kl}+\delta_{ks}}A_{ls}A_{jk}$ (32); $i^pA_{j_0j_1}A_{j_1j_2}\cdots A_{j_{p-1}j_0}=1$ for every closed path $(j_0,\dots,j_{p-1},j_0)$ of any graph on the vertices (33); and $(\prod_kB_k)|_{H_0}=1$ (34), while $\prod_kB_k\ne1$ on the whole Fock space.
--
--   Differences from the source:
--   - reading: (33) 'for any closed path on the graph' → for every closed walk of every simple graph on Fin m; reason: covers every graph Γ of Sec. 8 and every closed path in it
--   - reading: (34) 'which was false in F' → ∏_k B_k ≠ 1 on the Fock space; reason: the relation does not hold in F
--   - encoding: m LFMs → 1 ≤ m; reason: for m = 0 the empty product is I; the standing assumption is m ≥ 1
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, Eqs. (31)-(34) (p. 14)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8, Eqs. (31)-(34) (p. 14).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 8, Eqs. (31)-(34)** (p. 14). The operators `B_k = -i c_{2k}c_{2k+1}` and `A_jk = -i c_{2j}c_{2k}` (`j ≠ k`) on `m`
LFMs satisfy `B_k† = B_k`, `A_jk† = A_jk`, `B_k² = 1`, `A_jk² = 1`, `A_kj = -A_jk` (31), `B_kB_l = B_lB_k`,
`A_jk B_l = (-1)^{δ_jl+δ_kl} B_l A_jk`, `A_jk A_ls = (-1)^{δ_jl+δ_js+δ_kl+δ_ks} A_ls A_jk` (32), and
`i^p A_{j_0j_1} ⋯ A_{j_{p-1}j_0} = 1` for every closed path of any graph on the vertices (33); restricted to `H_0`,
`∏_k B_k = 1` (34), which is false on the whole Fock space. -/
theorem eq_31_34 (m : ℕ) (hm : 1 ≤ m) :
    (∀ k : Fin m, (bOp m k)ᴴ = bOp m k ∧ bOp m k * bOp m k = 1) ∧
    (∀ j k : Fin m, j ≠ k → (aOp m j k)ᴴ = aOp m j k ∧ aOp m j k * aOp m j k = 1 ∧ aOp m k j = -aOp m j k) ∧
    (∀ k l : Fin m, bOp m k * bOp m l = bOp m l * bOp m k) ∧
    (∀ j k l : Fin m, j ≠ k → aOp m j k * bOp m l = ((-1 : ℂ) ^ ((if j = l then 1 else 0) + (if k = l then 1 else 0) : ℕ)) • (bOp m l * aOp m j k)) ∧
    (∀ j k l s : Fin m, j ≠ k → l ≠ s → aOp m j k * aOp m l s = ((-1 : ℂ) ^ ((if j = l then 1 else 0) + (if j = s then 1 else 0) + (if k = l then 1 else 0) + (if k = s then 1 else 0) : ℕ)) • (aOp m l s * aOp m j k)) ∧
    (∀ (G : SimpleGraph (Fin m)) (v : Fin m) (w : G.Walk v v),
      (Complex.I ^ w.length) • (w.darts.map (fun d => aOp m d.fst d.snd)).prod = 1) ∧
    restrictEven (List.ofFn (bOp m)).prod = 1 ∧ (List.ofFn (bOp m)).prod ≠ 1 := by sorry

end FermionicQC
