-- Prove2me | Theorems.hex_a4.hex_8c.Thm_BipartiteQS_InfoGain_theorem_4_27
-- name    : BipartiteQS.InfoGain.theorem_4_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:24.924485+00:00
-- url     : https://prove2.me/theorems/a48c5733-77dd-5d4f-8b26-2f3207ab9087
-- title:
--   Theorem 4.27 — information gain versus disturbance: I(A;E) ≤ 8√ε log d + 4μ(2√ε) (corrected: ε ≤ 1/4 or bound ≥ 2 log d)
-- statement:
--   Let $U$ be the Fourier transform of a finite abelian group $G$ labelling the basis of $\mathbb C^d$, $d=|G|$ (for $\mathbb Z_d$ the Fourier transform of dimension $d$), and let $E=\tfrac12E_0+\tfrac12E_1=\{\tfrac1{2d},U_r|i\rangle\}$ with $U_0=\mathbb 1$, $U_1=U$; write $|\psi_i\rangle$ for its states. Alice sends states drawn from $E$ to Eve and keeps a purifying reference system $A$: the joint state is $|\psi\rangle^{AS}$ with $\operatorname{Tr}_A|\psi\rangle\langle\psi|=\mathbb 1/d$. Eve performs a quantum operation $\Lambda:S\to\tilde S\otimes E$, keeps $E$ and forwards $\tilde E=\{\tfrac1{2d},\sigma_i\}$, $\sigma_i=\operatorname{Tr}_E\Lambda(|\psi_i\rangle\langle\psi_i|)$, to Bob. If $\sum_i\tfrac1{2d}\langle\psi_i|\sigma_i|\psi_i\rangle\ge1-\epsilon$ with either $\epsilon\le\tfrac14$ or $2\log d\le8\sqrt\epsilon\log d+4\mu(2\sqrt\epsilon)$, then Eve's quantum mutual information with Alice's reference, in the state $\operatorname{Tr}_{\tilde S}(\mathbb 1_A\otimes\Lambda)(|\psi\rangle\langle\psi|)$, obeys
--   $$I(A;E)\le8\sqrt\epsilon\log d+4\mu(2\sqrt\epsilon),\qquad\mu(x)=\min\{-x\log x,\tfrac1e\},$$
--   with logarithms to base 2.
--
--   Differences from the source:
--   - correction: ε unrestricted (any disturbance ε) → hypothesis ε ≤ 1/4 ∨ 2 log d ≤ 8√ε log d + 4μ(2√ε); reason: for ε > 1/4 the argument x = 2√ε of μ exceeds 1, μ(x) < 0 and the bound equals 4x log(d/x); since I(A;E) ≤ 2S(A) = 2 log d always, the claim holds whenever this bound is ≥ 2 log d, and for 1/4 < ε ≤ 1 − 1/d the bound 2x log(d/x) (x = 2√ε ∈ (1, 2)) is at least 2 log d (concave in x, checked at both ends); otherwise ε > 1 − 1/d and the claim fails: d = 1 (I(A;E) = 0, bound negative), and for d ≥ 2 Eve keeping S as E and forwarding |0⟩⟨0| gives fidelity Σ_i (1/(2d))⟨ψ_i|0⟩⟨0|ψ_i⟩ = 1/d ≥ 1 − ε and I(A;E) = 2 log d (d = 2, ε = 1: 2 > 8 + 4μ(2) = 0); for ε ≤ 1/4 the printed proof goes through with Lemma 4.26 as corrected; excluded cases: exactly the failing ones, ε > 1/4 with 8√ε log d + 4μ(2√ε) < 2 log d
--   - generalization: U the Fourier transform of dimension d (of Z_d), or more generally the Fourier transform of any finite Abelian group labelling the states of E_0 (p. 151) → IsFourierTransform U: U h g = χ_g(h)/√|G| for some bijection g ↦ χ_g of a finite abelian group G (|G| = d) onto its characters, not required to be a group isomorphism; reason: specializes to the Fourier transform of Z_d (χ_g(h) = e^{2πigh/d}) and of Z_2^n (H^⊗n); any such U is a Fourier transform with its columns relabelled, which only permutes the labels i of E_1 and leaves the hypothesis and the conclusion unchanged
--   - encoding: Alice keeps a purifying reference system A → any finite type A and unit vector ψ on A × G with traceLeft |ψ⟩⟨ψ| = 𝟙/d; reason: the reference purifies S, whose state is the average 𝟙/d of E; every purification is included
--   - encoding: Eve performs a quantum operation on the received states, keeps E and forwards S̃ (modelled in the proof by a unitary on SE with E in |0⟩) → any CPTP map Λ : S → S̃ ⊗ E (QAlgorithms.IsChannel, S̃ ≅ ℂ^G, E any finite type); σ_i = Tr_E Λ(|ψ_i⟩⟨ψ_i|); Eve's state ρ^{AE} = Tr_S̃ (𝟙_A ⊗ Λ)(|ψ⟩⟨ψ|); reason: the statement allows any quantum operation and the proof's unitary is its Stinespring dilation; S̃ carries Ẽ, compared with E in ⟨ψ_i|σ_i|ψ_i⟩, so it is ℂ^G; same instances
--   - encoding: I(A;E); logarithms to base 2 (p. xviii); μ(x) = min{−x log x, 1/e} as printed → published DattaDiscord.mutualInfo (S(A) + S(E) − S(AE), bits); Real.logb 2; fannesMu; d = Fintype.card G; reason: Lean convention; same values
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 4.27, p. 151

import Mathlib
import Definitions.hex_6e.hex_57.Def_BipartiteQS_InfoGain_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo

namespace BipartiteQS.InfoGain

open QAlgorithms

/-- Theorem 4.27 (information gain versus disturbance), Christandl 2006,
arXiv:quant-ph/0604183v1, p. 151 (corrected: `ε ≤ 1/4` or the bound at least `2 log d`). `U` is a Fourier transform of the
finite abelian group `G` labelling the basis of `ℂ^d`, `d = |G|`, and `E = {1/(2d), U_r|i⟩}`.
Alice keeps a reference `A` purifying the system `S` (`|ψ⟩^{AS}` with `Tr_A |ψ⟩⟨ψ| = 𝟙/d`, the
average state of `E`); Eve applies a quantum operation `Λ : S → S̃E` (CPTP), keeps `E` and
forwards `Ẽ = {1/(2d), σ_i}`, `σ_i = Tr_E Λ(|ψ_i⟩⟨ψ_i|)`. If
`Σ_i (1/(2d)) ⟨ψ_i|σ_i|ψ_i⟩ ≥ 1 − ε` with `ε ≤ 1/4` or `2 log d ≤ 8√ε log d + 4μ(2√ε)`, then the quantum mutual information of
`ρ^{AE} = Tr_{S̃} (𝟙_A ⊗ Λ)(|ψ⟩⟨ψ|)` obeys `I(A;E) ≤ 8√ε log d + 4μ(2√ε)`. -/
theorem theorem_4_27 {G A E : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (U : Matrix G G ℂ) (hU : IsFourierTransform U)
    (ψ : EuclideanSpace ℂ (A × G)) (hψ : ‖ψ‖ = 1)
    (hpur : traceLeft (pureDensity ψ) = maxMixed G)
    (Λ : Superop G (G × E)) (hΛ : IsChannel Λ)
    (ε : ℝ) (hε : ε ≤ 1 / 4 ∨
      2 * Real.logb 2 (Fintype.card G : ℝ) ≤
        8 * Real.sqrt ε * Real.logb 2 (Fintype.card G : ℝ) + 4 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε))
    (hfid : 1 - ε ≤ ∑ x : G × Fin 2, mixedEnsembleWeight G x *
      overlap (mixedEnsembleState U x) (traceRight (Λ (mixedEnsembleState U x)))) :
    DattaDiscord.mutualInfo (traceMid (idTensorSuperop Λ (pureDensity ψ))) ≤
      8 * Real.sqrt ε * Real.logb 2 (Fintype.card G : ℝ) + 4 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε) := by sorry

end BipartiteQS.InfoGain
