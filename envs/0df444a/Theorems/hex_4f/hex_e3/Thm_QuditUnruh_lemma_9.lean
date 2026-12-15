-- Prove2me | Theorems.hex_4f.hex_e3.Thm_QuditUnruh_lemma_9
-- name    : QuditUnruh.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:12.273602+00:00
-- url     : https://prove2.me/theorems/4fe339cc-d51f-5bdf-9621-56ee7c8641c2
-- title:
--   Lemma 9 — rank-one Kraus operators of the complement $S_2^{(d)}$ of the $1\to2$ universal qudit cloner
-- statement:
--   For $d\ge2$, let $E_j=\frac1{\sqrt{d+1}}|j\rangle\langle j|$ and $E_{\vec n}=\frac1{\sqrt{4^{d-1}(d+1)}}|\psi(\vec n)\rangle\langle\psi(\vec n)|\sigma_z(\vec n)$ ($n_1=0$, $n_j\in\{0,1,2,3\}$). Then every $E$ has rank one, $S^{(d)}_2(\rho)=\sum_iE_i\rho E_i^\dagger$ for every operator $\rho$ on $\mathbb C^d$, and $\sum_iE_i^\dagger E_i=I$ (Eqs. (98)-(99)). Here $S_2^{(d)}(\rho)=\mathrm{Tr}_B(V_2\rho V_2^\dagger)$ is the complementary channel of the $1\to2$ universal qudit cloner, with its one-photon environment basis $|e_j\rangle$ identified with $|j\rangle$.
--
--   Differences from the source:
--   - reading: "the first block of the complementary channel of the 1 → 2 universal qudit cloner" → the complement S_2 = Tr_B(V_2 · V_2†) of the 1 → 2 cloner, whose environment is the single one-photon block, with |e_j⟩ ↔ |j⟩; reason: the 1 → 2 cloner has one environment block (N(1) ≅ {1, …, d}); with this basis order S_2(ρ) = (Tr(ρ) I + ρ^T)/(d+1), Eq. (101)
--   - reading: "form a set of rank-one Kraus operators" → each operator has rank one, Σ E ρ E† = S_2(ρ) for every ρ, and Σ E†E = I; reason: this is what the proof in Appendix A shows, Eqs. (98)-(99); a Kraus representation is linear, so all operators is the same as all states
--   - reading: Appendix A (p. 22): "n_1 is fixed to be equal to 1" → n_1 = 0, as in the statement of Lemma 9; reason: the statement governs; the two choices change |ψ(n⃗)⟩ by a global phase, which cancels in |ψ⟩⟨ψ|
--   - encoding: indices 1, …, d and n⃗ = (n_1, …, n_d) → Fin d and n : Fin d → Fin 4 with n 0 = 0; reason: Lean convention; same operators
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Lemma 9, p. 9

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_ea.hex_84.Def_QuditUnruh_Lemma9Kraus

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Lemma 9, p. 9:
"The following operators form a set of rank-one Kraus operators for the first block of the
complementary channel of the 1 → 2 universal qudit cloner `S_2^{(d)}`, in d-dimensions,
`(1/√(d+1))|1⟩⟨1|, …, (1/√(d+1))|d⟩⟨d|, (1/√(4^{d−1}(d+1))) |ψ(n⃗)⟩⟨ψ(n⃗)|σ_z(n⃗)`, where
`|ψ(n⃗)⟩ = ∑_{j=1}^d i^{n_j}|j⟩`, `σ_z(n⃗) = ∑_{j=1}^d (−1)^{n_j}|j⟩⟨j|`, `n⃗ = (n_1, …, n_d)`,
`n_1 = 0`, `n_{j≥2} ∈ {0, 1, 2, 3}`."

Appendix A (p. 21): "What remains to be shown is `S_2^{(d)}(ρ) = ∑_i E_i ρ E_i†` (98),
`I = ∑_i E_i† E_i` (99)."

Formalization: `S_2^{(d)}` is the complement `ρ ↦ Tr_B(V_2 ρ V_2†)` of the 1 → 2 cloner of
Definition 2; its environment is spanned by the one-photon states `|e_j⟩` (`e_j ∈ N(1)`), which
are identified with `|j⟩`. Reading: the "first block" is the whole complement of the
1 → 2 cloner (its environment is the single one-photon block). The appendix's "n_1 is fixed to be
equal to 1" (p. 22) differs from the statement's `n_1 = 0` only by a global phase of `|ψ(n⃗)⟩`,
which cancels in `|ψ⟩⟨ψ|`; the statement's `n_1 = 0` is used.
-/

namespace QuditUnruh

/-- **Lemma 9.** For `d ≥ 2`, the `d + 4^{d−1}` operators of Lemma 9 are rank one, form a Kraus
representation of the complementary channel `S_2^{(d)}` of the `1 → 2` universal qudit cloner
(environment basis `|e_j⟩ ↔ |j⟩`) on every input operator, and satisfy `∑_i E_i† E_i = I`. -/
theorem lemma_9 (d : ℕ) (hd : 2 ≤ d) :
    (∀ i, (lemma9Kraus d i).rank = 1) ∧
    (∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (e e' : Occ d (2 - 1)) (p q : Fin d),
        (e : Fin d → ℕ) = Pi.single p 1 → (e' : Fin d → ℕ) = Pi.single q 1 →
          chanE (clonerV d 2) ρ e e' =
            (∑ i, lemma9Kraus d i * ρ * (lemma9Kraus d i).conjTranspose) p q) ∧
    ∑ i, (lemma9Kraus d i).conjTranspose * lemma9Kraus d i = 1 := by sorry

end QuditUnruh
