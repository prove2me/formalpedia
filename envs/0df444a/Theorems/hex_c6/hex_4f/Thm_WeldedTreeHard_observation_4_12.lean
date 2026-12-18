-- Prove2me | Theorems.hex_c6.hex_4f.Thm_WeldedTreeHard_observation_4_12
-- name    : WeldedTreeHard.observation_4_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:46.604049+00:00
-- url     : https://prove2.me/theorems/c64fbd4d-5c74-5b38-9afa-dcdbc759bafe
-- title:
--   Observation 4.12 — Π_ρ V_t Π^⊥_ρ = A^→_{ρ,t} + A^←_{ρ,t}
-- statement:
--   For even $n\ge16$, a welded tree with a proper coloring, a $q$-query algorithm ($q\ge1$) with $\widetilde{cpWT}$, every step $t\in[T]$ and weld record $\rho$: $\Pi_\rho V_t\Pi^\perp_\rho=A^{\to}_{\rho,t}+A^{\leftarrow}_{\rho,t}$.
--
--   Differences from the source:
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Observation 4.12, p. 28

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Observation 4.12** (Miloschewsky–Podder, arXiv:2609.20651v1, Observation 4.12, p. 28). For any `t ∈ [T]` and
weld `ρ`, `Π_ρ V_t Π^⊥_ρ = A^→_{ρ,t} + A^←_{ρ,t}`.

**Formalization Note.** `Π^⊥_ρ = 1 − Π_ρ`; for any `q`-query algorithm (`q ≥ 1`) with `c̃pWT` and its step
decomposition, `T = 8q + 1`; `n ≥ 16` even, `l = n/2`. -/
theorem observation_4_12 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ numSteps q)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) :
    (projRho (n / 2) G W ρ).comp ((stepV (n / 2) G A t).comp (1 - projRho (n / 2) G W ρ)) =
      Adir (n / 2) G A ρ true t + Adir (n / 2) G A ρ false t := by sorry

end WeldedTreeHard
