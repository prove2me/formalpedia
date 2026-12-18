-- Prove2me | Theorems.hex_5a.hex_06.Thm_QMACollapse_lemma_3_2
-- name    : QMACollapse.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:17.617182+00:00
-- url     : https://prove2.me/theorems/5a0625b8-333c-5f3d-b853-7652d203c45b
-- title:
--   Lemma 3.2: Σ_t E_X ‖|ζ_{X,t}⟩‖² ≤ 1
-- statement:
--   In the notation of the proof of Theorem 3.1, for every unitary first stage $A$ of the server (depending on the classical table $\{c_{t,i}\}$), every register $D$ of distinct qubits holding $d$, and every pure auxiliary state $|\alpha\rangle$,
--   $$\sum_{t\in\{0,1\}^{\log T}}\mathop{\mathbb E}_X\big\||\zeta_{X,t}\rangle\big\|^2\le1,\qquad|\zeta_{X,t}\rangle=\Pi_XA\Big(\big(\textstyle\bigotimes_i|t_i,x_{i,t_i},k_{i,t_i}\rangle\big)|\psi_{y_{t,0},y_{t,1}}\rangle|\alpha\rangle\Big).$$
--
--   Differences from the source:
--   - encoding: |ζ_{X,t}⟩ = V_t Π_X A(...) on DBL → Π_X A(...) on the server's register (V_t omitted); reason: V_t is an isometry, so the norms agree
--   - encoding: A : CA → DB a unitary dilation → a unitary on the server's register (client message wires and workspace) with D a list of distinct wires of length (log T)(1 + n + λ); reason: dim CA = dim DB, so DB is identified with the same register
--   - generalization: n = λ, f a pseudorandom function (§3.1) → every n and every keyed function fk; reason: the lemma is unconditional; its proof uses neither
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Lemma 3.2, p. 13

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Lemma 3.2** (p. 13). `Σ_{t ∈ {0,1}^{log T}} E_X ‖|ζ_{X,t}⟩‖² ≤ 1`, for every unitary first stage
`A` of the server (depending on the classical table), every placement of the register `D`
holding `d`, and every pure auxiliary state `|α⟩`. -/
theorem lemma_3_2 (lam τ n w : ℕ) (fk : Basis lam → Basis τ → Basis (n + n))
    (A : Str → Matrix (Basis (msgLen lam τ n + w)) (Basis (msgLen lam τ n + w)) ℂ)
    (hA : ∀ c, A c ∈ Matrix.unitaryGroup (Basis (msgLen lam τ n + w)) ℂ)
    (dW : List (Fin (msgLen lam τ n + w))) (hdW : dW.Nodup)
    (hlen : dW.length = τ * blockLen lam n) (alpha : Ket w) (halpha : ‖alpha‖ = 1) :
    ∑ t : Basis τ, avg (fun X : ClawRand lam τ n => ‖zeta fk A dW alpha X t‖ ^ 2) ≤ 1 := by sorry

end QMACollapse
