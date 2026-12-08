-- Prove2me | Theorems.hex_49.hex_83.Thm_WeldedTreeHard_lemma_A_2
-- name    : WeldedTreeHard.lemma_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:39.850768+00:00
-- url     : https://prove2.me/theorems/4983ce85-cd60-5f60-a260-8163565e22e1
-- title:
--   Lemma A.2 — for every finite nonempty S: an isometry V_S and a purified cmfO_S with ‖(cmfO_S V_S − V_S cpO_S)Π_{≤d}‖ ≤ K′(d+3)/|S|^{1/4}, d ≤ |S|/2
-- statement:
--   There is an absolute constant $K'>0$ such that for every finite nonempty set $S$ there are a finite register $P_S$ with initial state $|\perp\rangle_{P_S}$, an isometry $V_S:H(\mathcal I_S)\to H(P_S)$ ($V_S^\dagger V_S=1$, $V_S|\perp\rangle_{\mathcal I_S}=|\perp\rangle_{P_S}$) and an oracle $cmfO_S$ (forward and inverse queries, any answer map $g:S\to\{0,1\}^l$) that is a purified realization of the uniformly random permutation oracle $O_S$, such that for every $d\in\mathbb N_0$ with $d\le|S|/2$, $\|(cmfO_SV_S-V_S\,cpO_S)\Pi_{\le d,\mathcal I_S}\|\le K'(d+3)/|S|^{1/4}$ (115).
--
--   Differences from the source:
--   - reading: "an oracle cmfO_S" (unconstrained) → cmfO_S a purified realization of O_S, with P_S initialized to |⊥⟩_{P_S} = V_S|⊥⟩_{I_S}; reason: as printed (115) is trivial with cmfO_S := V_S cpO_S V_S†; the proof (p. 54) builds cmfO_S from the Lemma A.1 oracles with this initialization, and Lemma 2.9 uses it as "a purified realization of O_S"
--   - reading: "There exists a constant K′" → one absolute constant C > 0 chosen before n, the instance, q (or t, m), the algorithm, its workspace and its output map; reason: the standard meaning of O(·); the proof uses only absolute constants (planning brief, standing assumption)
--   - encoding: cmfO_S, cpO_S (answer register unspecified) → forward/inverse queries X = {0,1} × S with answer map g : S → {0,1}^l; one construction for every l and g; reason: the function-XOR form (112) of Appendix A
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma A.2, p. 51

import Mathlib
import Definitions.hex_f0.hex_86.Def_WeldedTreeHard_PermOracle

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma A.2** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma A.2, p. 51). Let `S` be an arbitrary finite
nonempty set. There exists a constant `K'`, a register `P_S`, an isometry `V_S : H(I_S) → H(P_S)`, and an
oracle `cmfO_S` such that for every `d ∈ ℕ_0` such that `d ≤ |S|/2`,
`‖(cmfO_S V_S − V_S cpO_S) Π_{≤d,I_S}‖ ≤ K'(d + 3)/|S|^{1/4}` (115).

**Formalization Note.** `K' > 0` is one absolute constant chosen before `S` and `d`. As built in the proof
(p. 54) and used in Lemma 2.9, the register `P_S` is initialized to `|⊥⟩_{P_S} = V_S |⊥⟩_{I_S}` and
`cmfO_S` is a purified realization of the uniformly random permutation oracle `O_S`
(`IsPurifiedRealization`); `V_S†V_S = 1`. `cmfO_S` and `cpO_S` answer forward and inverse queries
(`X = {0,1} × S`) with an answer map `g : S → {0,1}^l`; one construction serves every `l` and `g`. -/
theorem lemma_A_2 :
    ∃ K' : ℝ, 0 < K' ∧
      ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S],
      ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (p₀ : P)
        (V : Hil (InjS S) →L[ℂ] Hil P)
        (cmf : (l : ℕ) → (S → Qubits l) →
          (Hil (((Bool × S) × Qubits l) × P) →L[ℂ] Hil (((Bool × S) × Qubits l) × P))),
        (ContinuousLinearMap.adjoint V).comp V = 1 ∧
        V (WeldedPath.ket (⊥ : InjS S)) = WeldedPath.ket p₀ ∧
        (∀ l : ℕ, IsPurifiedRealization l (cmf l) p₀) ∧
        ∀ (l : ℕ) (g : S → Qubits l) (d : ℕ), (d : ℝ) ≤ (Fintype.card S : ℝ) / 2 →
          ‖((cmf l g).comp (liftLast V) - (liftLast V).comp (cpOS g)).comp
              (liftLast (projLeS d))‖ ≤
            K' * ((d : ℝ) + 3) / (Fintype.card S : ℝ) ^ ((1 : ℝ) / 4) := by sorry

end WeldedTreeHard
