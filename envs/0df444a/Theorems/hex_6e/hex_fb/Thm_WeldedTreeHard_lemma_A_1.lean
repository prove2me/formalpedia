-- Prove2me | Theorems.hex_6e.hex_fb.Thm_WeldedTreeHard_lemma_A_1
-- name    : WeldedTreeHard.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:51.509275+00:00
-- url     : https://prove2.me/theorems/6efb3fa2-fcc0-5059-8421-9553c937c452
-- title:
--   Lemma A.1 — for |D| = 4^k: an isometry V_D and purified oracles cmfO^{g,b}_{D,x} with (113) and ‖(cmfO V_D − V_D cpO)Π_{≤d}‖ ≤ min{2, K(d+3)/|D|^{1/4}}
-- statement:
--   There is an absolute constant $K>0$ such that for every set $D$ with $|D|=4^k$ there are a finite register $P_D$ with a state $|\perp\rangle_{P_D}$, an isometry $V_D:H(\mathcal I_D)\to H(P_D)$ ($V_D^\dagger V_D=1$, $V_D|\perp\rangle_{\mathcal I_D}=|\perp\rangle_{P_D}$) and operators $cmfO^{g,b}_{D,x}$ on $H(Y)\otimes H(P_D)$ (for every $l$ and $g:D\to\{0,1\}^l$) such that: (113) for every algorithm (finite workspace, forward and inverse queries) and maps $g_1,\dots,g_T$, $\mathrm{Tr}_{P_D}\rho(|\Psi_T\rangle)=\mathbb E_{\sigma\sim\mathrm{Sym}(D)}\rho(|\psi_{\sigma,T}\rangle)$; (114) for all $d,x,b,g$, $\|(cmfO^{g,b}_{D,x}V_D-V_D\,cpO^{g,b}_{D,x})\Pi_{\le d,\mathcal I_D}\|\le\min\{2,K(d+3)/|D|^{1/4}\}$; and when $|D|=1$ the left side of (114) is $0$.
--
--   Differences from the source:
--   - reading: "There exists a constant K" → one absolute constant C > 0 chosen before n, the instance, q (or t, m), the algorithm, its workspace and its output map; reason: the standard meaning of O(·); the proof uses only absolute constants (planning brief, standing assumption)
--   - reading: "For some algorithm A and maps g_1, …, g_T … Then (113)" → (113) for every algorithm and every g_1, …, g_T, with one construction depending on D only; reason: the construction is fixed before the algorithm (uniform twirl of [Car26], p. 51)
--   - encoding: "Eq. (114) is exact" → the norm in (114) equals 0; reason: exactness of an operator inequality
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma A.1 (Consequence of Section 5 in [Car26]), p. 50

import Mathlib
import Definitions.hex_f0.hex_86.Def_WeldedTreeHard_PermOracle

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma A.1** (Consequence of Section 5 in [Car26]; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma A.1,
pp. 50–51). Let `D` be a set with `|D| = 4^k` for some `k ∈ ℕ_0`. There exists a constant `K`, a register
`P_D`, an isometry `V_D : H(I_D) → H(P_D)` where `V_D†V_D = 1` and `|⊥⟩_{P_D} = V_D |⊥⟩_{I_D}`, and operators
`cmfO^{g,b}_{D,x}` on `H(Y) ⊗ H(P_D)` such that: for every algorithm `A` and maps `g_1, …, g_T : D → {0,1}^l`,
`Tr_{P_D} ρ(|Ψ_T⟩) = E_{σ ∼ Sym(D)} ρ(|ψ_{σ,T}⟩)` (113); and for any `d ∈ ℕ_0`, `x ∈ D`, `b ∈ {0,1}` and `g`,
`‖(cmfO^{g,b}_{D,x} V_D − V_D cpO^{g,b}_{D,x}) Π_{≤d,I_D}‖ ≤ min{2, K(d + 3)/|D|^{1/4}}` (114). When `|D| = 1`,
(114) is exact.

**Formalization Note.** `K > 0` is one absolute constant, chosen before `D`, `k`, `d`, `x`, `b`, `g` and the
algorithm; the construction `(P_D, V_D, cmfO)` depends on `D` only (one family of operators for every
`l` and `g`). `|Ψ_T⟩ = A_T cmfO^{g_T}_D ⋯ A_1 cmfO^{g_1}_D A_0 |0⟩_A |⊥⟩_{P_D}` with
`cmfO^g_D = Σ_{b,x} |b, x⟩⟨b, x|_X ⊗ cmfO^{g,b}_{D,x}`, and `|ψ_{σ,T}⟩ = A_T O^{g_T}_σ ⋯ A_1 O^{g_1}_σ A_0 |0⟩_A`
(`IsPurifiedRealization`); every algorithm has a finite workspace and may make forward and inverse
queries. "Exact" means the norm in (114) is `0`. -/
theorem lemma_A_1 :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D : Type) [Fintype D] [DecidableEq D] (k : ℕ), Fintype.card D = 4 ^ k →
      ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (p₀ : P)
        (V : Hil (InjS D) →L[ℂ] Hil P)
        (cmf : (l : ℕ) → (D → Qubits l) → Bool → D →
          (Hil (Qubits l × P) →L[ℂ] Hil (Qubits l × P))),
        (ContinuousLinearMap.adjoint V).comp V = 1 ∧
        V (WeldedPath.ket (⊥ : InjS D)) = WeldedPath.ket p₀ ∧
        (∀ l : ℕ, IsPurifiedRealization l (fun g => ctrlQ (cmf l g)) p₀) ∧
        (∀ (l : ℕ) (g : D → Qubits l) (d : ℕ) (x : D) (b : Bool),
          ‖((cmf l g b x).comp (liftLast V) - (liftLast V).comp (cpOg g b x)).comp
              (liftLast (projLeS d))‖ ≤
            min 2 (K * ((d : ℝ) + 3) / (Fintype.card D : ℝ) ^ ((1 : ℝ) / 4))) ∧
        (Fintype.card D = 1 → ∀ (l : ℕ) (g : D → Qubits l) (d : ℕ) (x : D) (b : Bool),
          ‖((cmf l g b x).comp (liftLast V) - (liftLast V).comp (cpOg g b x)).comp
              (liftLast (projLeS d))‖ = 0) := by sorry

end WeldedTreeHard
