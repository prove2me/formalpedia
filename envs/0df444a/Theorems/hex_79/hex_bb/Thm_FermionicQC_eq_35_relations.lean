-- Prove2me | Theorems.hex_79.hex_bb.Thm_FermionicQC_eq_35_relations
-- name    : FermionicQC.eq_35_relations
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:11.045964+00:00
-- url     : https://prove2.me/theorems/79bbb1d8-c675-5101-94a6-ca4b8987eaad
-- title:
--   Sec. 8, Eq. (35) relations (p. 15) — Eq. (35): the edge operators satisfy (31), (32), (34) but not (33)
-- statement:
--   For every connected graph, orientation $\varepsilon$ and vertex-wise edge orders, the edge-qubit operators $\tilde B_k=\prod_{j:(j,k)\in E}\sigma^z_{jk}$ and $\tilde A_{jk}=\varepsilon_{jk}\sigma^x_{jk}\prod_{l:(l,j)<_j(k,j)}\sigma^z_{lj}\prod_{s:(s,k)<_k(j,k)}\sigma^z_{sk}$ satisfy the analogues of (31) and (32) (for edges $(j,k)$, $(l,s)$) and of (34), $\prod_k\tilde B_k=1$; but not (33): for every cycle the operator $\tilde C=i^p\tilde A_{j_0j_1}\cdots\tilde A_{j_{p-1}j_0}$ is not the identity.
--
--   Differences from the source:
--   - reading: 'but not (33)' → for every cycle (closed walk without repeated vertices) C̃ ≠ 1; reason: the cycle relation fails for every cycle
--   - encoding: Γ = (M, E) connected, unoriented; orientation ε; vertex-wise edge orders → SimpleGraph (Fin m), G.Connected; ε : Fin m → Fin m → ℤ with IsOrientation; rk with IsEdgeOrder (injective ranks on neighbours); reason: every orientation and every linear order of incident edges is of this form
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, Eq. (35) relations (p. 15)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8, Eq. (35) relations (p. 15).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 8, Eq. (35) relations** (p. 15). For every connected graph, orientation and vertex-wise edge orders, the
edge-qubit operators `B̃_k`, `Ã_jk` satisfy the relations analogous to (31), (32) and (34), but not (33): for every
cycle the operator `C̃ = i^p Ã_{j_0j_1} ⋯ Ã_{j_{p-1}j_0}` is not the identity. -/
theorem eq_35_relations (m : ℕ) (G : SimpleGraph (Fin m)) (hG : G.Connected) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ)
    (hε : IsOrientation G ε) (hrk : IsEdgeOrder G rk) :
    (∀ k : Fin m, (bTilde G k)ᴴ = bTilde G k ∧ bTilde G k * bTilde G k = 1) ∧
    (∀ j k : Fin m, G.Adj j k → (aTilde G ε rk j k)ᴴ = aTilde G ε rk j k ∧
      aTilde G ε rk j k * aTilde G ε rk j k = 1 ∧ aTilde G ε rk k j = -aTilde G ε rk j k) ∧
    (∀ k l : Fin m, bTilde G k * bTilde G l = bTilde G l * bTilde G k) ∧
    (∀ j k l : Fin m, G.Adj j k → aTilde G ε rk j k * bTilde G l = ((-1 : ℂ) ^ ((if j = l then 1 else 0) + (if k = l then 1 else 0) : ℕ)) • (bTilde G l * aTilde G ε rk j k)) ∧
    (∀ j k l s : Fin m, G.Adj j k → G.Adj l s →
      aTilde G ε rk j k * aTilde G ε rk l s = ((-1 : ℂ) ^ ((if j = l then 1 else 0) + (if j = s then 1 else 0) + (if k = l then 1 else 0) + (if k = s then 1 else 0) : ℕ)) • (aTilde G ε rk l s * aTilde G ε rk j k)) ∧
    (List.ofFn (bTilde G)).prod = 1 ∧
    ∀ (v : Fin m) (w : G.Walk v v), w.IsCycle → cycleOp G ε rk w ≠ 1 := by sorry

end FermionicQC
