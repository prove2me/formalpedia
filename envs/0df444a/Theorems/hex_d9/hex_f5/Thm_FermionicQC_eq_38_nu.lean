-- Prove2me | Theorems.hex_d9.hex_f5.Thm_FermionicQC_eq_38_nu
-- name    : FermionicQC.eq_38_nu
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:09.834361+00:00
-- url     : https://prove2.me/theorems/d9f5d9fd-d414-5da7-8daa-bd2b07caa4e4
-- title:
--   Sec. 8, Eq. (38) (p. 15) — Eq. (38): the *-homomorphism νⱼₖ simulating U{j,k} on the qubits Sⱼₖ
-- statement:
--   On two LFMs, $A=-ic_0c_2=-\sigma^y[0]\sigma^x[1]$, $B'=-ic_0c_1=\sigma^z[0]$, $B''=-ic_2c_3=\sigma^z[1]$, and $A,B',B''$ generate the algebra $\mathcal G$ of parity-preserving two-qubit operators. For every connected graph, orientation, edge orders and edge $(j,k)$, the map $\nu_{jk}$ defined by the substitution $A\mapsto\tilde A_{jk}$, $B'\mapsto\tilde B_j$, $B''\mapsto\tilde B_k$ in the expansion of $U$ is linear, multiplicative on $\mathcal G$, commutes with $\dagger$ and maps $1$ to $1$; it is the unique such map; $\nu_{jk}(U)$ acts only on the qubits $S_{jk}$ of the edges incident to $j$ or $k$; and $U\{j,k\}$ is simulated by $\nu_{jk}(U)$: $JU\{j,k\}|_{H_0}=\nu_{jk}(U)J$ for every $J$ of the isomorphism $\mu$ and every parity-preserving $U$.
--
--   Differences from the source:
--   - encoding: ν_jk, the *-homomorphism extending (38) → nuMap: the substitution in the orthogonal expansion U = Σ_t tr(M_t† U)/4 · M_t over the eight monomials M_t = A^{t_1}B′^{t_2}B″^{t_3}; reason: the expansion is the unique expansion of a parity-preserving U in the monomials; the homomorphism properties are claims of the theorem
--   - encoding: *-homomorphism G → L(B^{⊗S_jk}) → properties stated on parity-preserving arguments, operators on all edge qubits supported on S_jk; reason: same map; the support clause is IsSupportedOn
--   - encoding: Γ = (M, E) connected, unoriented; orientation ε; vertex-wise edge orders → SimpleGraph (Fin m), G.Connected; ε : Fin m → Fin m → ℤ with IsOrientation; rk with IsEdgeOrder (injective ranks on neighbours); reason: every orientation and every linear order of incident edges is of this form
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, Eq. (38) (p. 15)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8, Eq. (38) (p. 15).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 8, Eq. (38)** (p. 15). On two LFMs, `A = -i c_0c_2 = -σ^y[0]σ^x[1]`, `B′ = -i c_0c_1 = σ^z[0]`,
`B″ = -i c_2c_3 = σ^z[1]`, and they generate the algebra `G` of parity-preserving two-qubit operators. For every
edge `(j,k)` the substitution `ν_jk : A ↦ Ã_jk, B′ ↦ B̃_j, B″ ↦ B̃_k` extends to a (unique) unital *-algebra
homomorphism from `G` to the operators acting only on the qubits `S_jk` of the edges incident to `j` or `k`, and
`U{j,k}` is simulated by `ν_jk(U)`: `J U{j,k}|_{H_0} = ν_jk(U) J` for every `J` of the isomorphism `µ`. -/
theorem eq_38_nu :
    aOp 2 0 1 = -pauliString ![pauliY, pauliX] ∧ bOp 2 0 = pauliString ![pauliZ, 1] ∧
    bOp 2 1 = pauliString ![1, pauliZ] ∧
    Algebra.adjoin ℂ {aOp 2 0 1, bOp 2 0, bOp 2 1} = physAlg 2 ∧
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (hG : G.Connected) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ)
      (hε : IsOrientation G ε) (hrk : IsEdgeOrder G rk) (j k : Fin m), G.Adj j k →
      (∀ X Y : Op 2, IsParityPreserving X → IsParityPreserving Y →
        nuMap G ε rk j k (X * Y) = nuMap G ε rk j k X * nuMap G ε rk j k Y) ∧
      (∀ (c : ℂ) (X Y : Op 2), nuMap G ε rk j k (c • X + Y) = c • nuMap G ε rk j k X + nuMap G ε rk j k Y) ∧
      (∀ X : Op 2, nuMap G ε rk j k Xᴴ = (nuMap G ε rk j k X)ᴴ) ∧
      nuMap G ε rk j k 1 = 1 ∧ nuMap G ε rk j k (aOp 2 0 1) = aTilde G ε rk j k ∧
      nuMap G ε rk j k (bOp 2 0) = bTilde G j ∧ nuMap G ε rk j k (bOp 2 1) = bTilde G k ∧
      (∀ f : Op 2 →ₗ[ℂ] EOp G.edgeSet,
        (∀ X Y : Op 2, IsParityPreserving X → IsParityPreserving Y → f (X * Y) = f X * f Y) →
        f 1 = 1 → f (aOp 2 0 1) = aTilde G ε rk j k → f (bOp 2 0) = bTilde G j → f (bOp 2 1) = bTilde G k →
        ∀ U : Op 2, IsParityPreserving U → f U = nuMap G ε rk j k U) ∧
      (∀ U : Op 2, IsSupportedOn (nuMap G ε rk j k U) (edgesAt G j k)) ∧
      ∀ (J : Matrix (G.edgeSet → Fin 2) (EvenIdx m) ℂ), IsMuMap G ε rk J → ∀ U : Op 2, IsParityPreserving U →
        J * restrictEven (lfmApply U ![j, k]) = nuMap G ε rk j k U * J := by sorry

end FermionicQC
