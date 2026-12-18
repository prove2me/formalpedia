-- Prove2me | Theorems.hex_51.hex_be.Thm_RandQLDPCGV_lemma_3_11
-- name    : RandQLDPCGV.lemma_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:49.861211+00:00
-- url     : https://prove2.me/theorems/51be8a08-9d9d-5dfd-83b7-022ae2513ef4
-- title:
--   Lemma 3.11 — Hamada's twirl for shifted codes (corrected: shift $v$ uniform in $\mathbb F_p^{2N}$)
-- statement:
--   Let $u_1,\dots,u_t\in\mathbb F_p^{2N}$ be a basis of an isotropic subspace $L$, let $\mathcal N$ be a single-qudit channel with Pauli part $\mathcal N_P$, and let $\mathcal R_0$ be a channel with Kraus operators $\{B_i\}$. For $v\in\mathbb F_p^{2N}$ let $s(v)=(\langle v,u_j\rangle_{\rm sym})_j$ be its syndrome, $\Pi_v=P(v)$, and $\mathcal R_v$ the recovery with Kraus operators $\Pi_vB_i\Pi_v^\dagger$. If $v$ is uniform in $\mathbb F_p^{2N}$ (equivalently, $s$ is uniform in $\mathbb F_p^t$ and $v$ is uniform among the vectors of syndrome $s$), then
--   $$\mathbb E_v\Big[F_e\big(C_{s(v)},\mathcal R_v\circ\mathcal N^{\otimes N}\big)\Big]=F_e\big(C_0,\mathcal R_0\circ\mathcal N_P^{\otimes N}\big).\qquad(4)$$
--
--   This reduces the analysis of general memoryless channels to their Pauli part.
--
--   Differences from the source:
--   - correction: s uniform in F_p^t with a fixed vector v_s of syndrome s, Π_s = P(v_s), R_s with Kraus Π_s B_i Π_s^† → v uniform in F_p^{2N}, s = s(v), Π_v = P(v), R_v with Kraus Π_v B_i Π_v^†; reason: with a fixed choice of v_s the identity is false: for N = 1, p = 2, L = {0} (t = 0), N with the single Kraus operator U = (I + iX)/√2 and R_0 with the single Kraus operator U^†, the left side is 1 for v ∈ {0, X} and 0 for v ∈ {Y, Z}, while the right side is 1/2; the proof itself averages over v uniform within each syndrome class (PDF 17), justified by the false claim that the fidelity does not depend on v_s. See DISPROOF.md
--   - reading: P(a, b) = X(a)Z(b) "up to a scalar phase" → phase fixed: X(a)Z(b) for odd p, i^{a·b}X(a)Z(b) for p = 2; reason: for p = 2 without a phase (XZ)² = −I and the shifted codes can be {0}; the phase changes no commutation relation and no |c_{j,a}|²
--   - encoding: channels and F_e → finite Kraus families with Σ K†K = I; F_e(σ, Q) = Σ_j |Tr(σ K_j)|²; σ(C) = projector onto C divided by dim C; reason: Definition 3.10
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Lemma 3.11, p. 15 (PDF 17)

import Mathlib
import Definitions.hex_63.hex_a4.Def_RandQLDPCGV_Quantum

namespace RandQLDPCGV

open Matrix

/-- Lemma 3.11 ([Ham03]; arXiv:2610.02648v1, p. 15), corrected: the shift `v` is uniform in
`F_p^{2N}` (so that `s = syn(v)` is uniform in `F_p^t` and `v` is uniform among the vectors of
syndrome `s`). With `Π_v = P(v)`, `C_{syn(v)} = Π_v C_0`, and the recovery `R_v` with Kraus operators
`Π_v B_i Π_v†`,
`E_v[F_e(C_{syn(v)}, R_v ∘ N^{⊗N})] = F_e(C_0, R_0 ∘ N_P^{⊗N})`. -/
theorem lemma_3_11 {p : ℕ} [Fact p.Prime] {N t r r₀ : ℕ} (u : Fin t → QV p (Fin N))
    (hu : LinearIndependent (ZMod p) u)
    (hiso : IsIsotropic (Submodule.span (ZMod p) (Set.range u)))
    (K : Fin r → Matrix (ZMod p) (ZMod p) ℂ) (hK : IsChannel K)
    (B : Fin r₀ → Matrix (Fin N → ZMod p) (Fin N → ZMod p) ℂ) (hB : IsChannel B) :
    (∑ v : QV p (Fin N), entFidelity (codeState (shiftedCode u (syndrome u v)))
        (composeKraus (fun i => pauliMat v * B i * (pauliMat v)ᴴ)
          (tensorKraus (ι := Fin N) K))) / (p : ℝ) ^ (2 * N) =
      entFidelity (codeState (shiftedCode u 0))
        (composeKraus B (tensorKraus (ι := Fin N) (pauliPartKraus K))) := by sorry

end RandQLDPCGV
