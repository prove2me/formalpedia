-- Prove2me | Theorems.hex_bd.hex_2e.Thm_CVShadowTomo_theorem_11
-- name    : CVShadowTomo.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:01.228129+00:00
-- url     : https://prove2.me/theorems/bd2e4d3c-5c8e-5c44-9143-c33005c36dc9
-- title:
--   Theorem 11 — heterodyne CV classical shadows: sample counts (102), (104) (corrected: conjugated pairing (67)/(69); POVM normalised by $(2\pi)^{-m}$)
-- statement:
--   CV classical shadows via local heterodyne detection. Let $\rho$ be a state of $m\ge1$ modes, $r\in\mathbb N$, $0\le\alpha<n$, $\epsilon>0$, $\delta\in(0,1)$, with $E_r^{(n)}=\max_{|A|\le r}\operatorname{Tr}(\rho_AH_r^n)<\infty$, and $0<\eta<R$ with a smooth cutoff $\xi_{\eta,R}$ (75). Let
--   $$M=\min\{M'\in\mathbb N:\eta^2>2M'^2,\ 2(1+M')^{\frac{\alpha-n}2}E_r^{(n)}+\delta_0(\eta,M',\tfrac\alpha2,r)\le\tfrac\epsilon2\}\quad(101)$$
--   (the set is assumed nonempty). Each round is a heterodyne measurement of $\rho$ with outcome density $\langle x|\rho|x\rangle/(2\pi)^m$; $\hat\rho_A(M)=\sum_{\mathbf n_1,\mathbf n_2}\hat\rho(\tilde Z_{\mathbf n_2\mathbf n_1})|\mathbf n_1\rangle\langle\mathbf n_2|$ with $\hat\rho(\tilde Z_{\mathbf n_2\mathbf n_1})=\int\tilde\chi_{\mathbf n_2\mathbf n_1}(u)(e^{\frac14\|u\|^2-iu^\intercal\Omega x_A})^*\frac{d^{2r}u}{(2\pi)^r}$, $\sigma_A^{(N)}(M)$ the average of $N$ independent rounds, and $\tilde\Sigma_r^{(\alpha)}(M,R)=\|K_r(M,R)\|_\infty$.
--   1. If $N\ge\frac{(M+1)^{2r}}{3\epsilon^2}\log\frac{2[m(M+1)]^r}{\delta}\big[24\tilde\Sigma_r^{(\alpha)}(M,R)^2+4(\tilde\Sigma_r^{(\alpha)}(M,R)+E_r^{(\alpha)}+\delta_0(\eta,M,\frac\alpha2,r))\epsilon\big]$ (102), then with probability at least $1-\delta$, $\|\sigma_A^{(N)}(M)-\rho_A\|_1^{(\alpha)}\le\epsilon$ (103) for every region $A$ with $|A|\le r$.
--   2. If $N\ge\frac{(M+1)^{2r}}{3\epsilon^2}\log\frac{2L(M+1)^r}{\delta}\big[\cdots\big]$ (104), then for every family of $L$ observables $O_j$ on regions $A_j$ of size at most $r$ with $\|H_r^{-\alpha/2}O_jH_r^{-\alpha/2}\|_\infty\le1$, with probability at least $1-\delta$, $\max_j|\operatorname{Tr}[O_j(\sigma_{A_j}^{(N)}(M)-\rho_{A_j})]|\le\epsilon$ (105).
--
--   Differences from the source:
--   - correction: ρ̂(Z̃_{n2n1}) = ∫_{ℝ^{2r}} χ̃_{n2n1}(u) e^{¼‖u‖² − iu^⊺Ωx} d^{2r}u/(2π)^r (p. 15, and (99)) → ρ̂(Z̃_{n2n1}) = ∫ χ̃_{n2n1}(u) (e^{¼‖u‖² − iu^⊺Ωx_A})^* d^{2r}u/(2π)^r (`hetEntry`); reason: the paper’s general pairing (67)/(69) has χ̂(u)^*, and the proof needs E[ρ̂_A(M)] = 𝒫̃_M(ρ_A) (p. 15, “From Lemma 6”). Under the heterodyne law E[e^{−iu^⊺Ωx}] = e^{−¼‖u‖²}χ_ρ(u) (check on coherent ρ = |z⟩⟨z|: both sides e^{−½‖u‖² − iu^⊺Ωz}), so the printed formula has mean ∫χ̃(u)χ_ρ(u) = Tr[Z̃ ΠρΠ] (Π the parity), e.g. −Tr[Z̃_{10}ρ] for a radial ξ, and σ_A^{(N)}(M) does not converge to ρ_A for states with ⟨0|ρ|1⟩ ≠ 0; with the conjugate the mean is ∫χ̃(u)χ_ρ(−u) = Tr[Z̃ρ] by (34). Excluded cases: none (only the estimator changes)
--   - correction: heterodyne POVM {(2π)^{−m/2}|x⟩⟨x|} (11), (96) → outcome law with density ⟨x|ρ|x⟩/(2π)^m on ℝ^{2m} (`hetLaw`); reason: completeness (24) and (43) give ∫ d^{2m}x/(2π)^m |x⟩⟨x| = I; the printed normalisation is not a POVM for m ≥ 1 (typo). Excluded cases: none
--   - reading: “N ≥ inf_{0<η<R}(…)” in (102), (104), with η already fixed in (101) and in the estimator → N ≥ the bracket evaluated at the fixed η of (101) and of the estimator; reason: the proof (p. 16) establishes the bound at the η used; the inf only records that η may be chosen to minimise it
--   - reading: M := min{M′ ∈ ℕ : …} (101) → hypothesis that the set of admissible M′ is nonempty, and M its least element (`mHet`, Nat.sInf); reason: (101) defines M only when the set is nonempty; the theorem presupposes it
--   - reading: 𝒫̃_M and Z̃ built from “the” smooth function ξ_{η,R} with (75) → every smooth ξ with (75) for the given 0 < η < R; reason: the paper fixes an unspecified admissible ξ; Σ̃ and the estimator use the same ξ
--   - encoding: operators on ℋ_m = L²(ℝ^m), trace class 𝒯₁, trace norm ‖·‖₁, states 𝒟(ℋ_m) → Fock-basis coefficient arrays on ℓ²(ℕ^m) (`Op`), the published nuclear trace class, `traceSize` (valued in [0, ∞], = ∞ off the trace class) and `State` (Dependency50.P33); reason: the Fock basis {|n⟩} is an orthonormal basis of L²(ℝ^m) (p. 6); the same operators, norms and states
--   - encoding: D(x) = e^{−ix^⊺ΩR} (20), characteristic function χ_Z(x) = Tr[Z D(x)] (28), block ordering R = (X_1..X_m, P_1..P_m) → Fock coefficients ⟨n|D(x)|n′⟩ = Π_j displacementMatrix(α_j(x))(n_j, n′_j) with α_j(x) = (x_j + i x_{j+m})/√2 (published Dependency50.P39 single-mode ⟨k|exp(z a† − z̄ a)|l⟩); χ_Z(x) = Σ_n Σ_k ⟨n|Z|k⟩⟨k|D(x)|n⟩; reason: this is (22) of the paper; phase-space points are functions on `ι ⊕ ι` with `inl j` = x_j, `inr j` = x_{j+m}; no other convention is involved
--   - encoding: operators given by their characteristic function: U_S Z U_S^† (35), 𝒢_{X,Y}(Z) (46), U_T^†|0⟩⟨0|U_T → `ofChar χ`, the Weyl inversion (29) ⟨n|Z|n′⟩ = ∫ d^{2m}x/(2π)^m χ(x)⟨n|D(−x)|n′⟩; U_S Z U_S^† = ofChar(x ↦ χ_Z(S^{−1}x)); reason: (29) inverts (28) on trace-class operators, and U_S^† D(x) U_S = D(S^{−1}x) by (35); only conjugation by U_S enters, so the metaplectic phase of U_S is irrelevant
--   - reading: “for any region A of size |A| ≤ r … with probability at least 1 − δ” → the failure event ∃A, |A| ≤ r, with error > ε has probability (outer measure of the product law) at most δ; reason: the quantifier order is ambiguous; the proof’s union bound (95) gives the simultaneous event, which implies the per-region reading; bounding the failure probability is the same statement for measurable events
--   - reading: E_r^{(α)} (used in (86), (89), (102), (104), never defined); H_r on a region with |A| < r → E_r^{(α)} = max_{|A|≤r} Tr(ρ_A H_A^α) and H_A = I + N_A on the modes of A (`momentMax`, `moment` in [0, ∞]); reason: the proof (p. 14) bounds ‖H_r^{α/2}𝒫_M(ρ_A)H_r^{α/2}‖_∞ ≤ E_r^{(α)}, which is this quantity; H acts on the modes of the region
--   - reading: L observables O_j (possibly unbounded) on regions A_j with ‖H_r^{−α/2}O_jH_r^{−α/2}‖_∞ ≤ 1, and Tr[O_j X] → Hermitian contractions B_j = H^{−α/2}O_jH^{−α/2} (`IsHermitianOp`, `IsContraction`), O_j = H^{α/2}B_jH^{α/2}, and Tr[O_jX] := Tr[B_j H^{α/2}XH^{α/2}] (`obsPair`); reason: the duality pairing used in the proofs of Proposition 8 and Theorems 9, 11 (p. 11); quantifying over B_j is quantifying over the admissible O_j
--   - encoding: an m-mode system (m implicit, ≥ 1) → hypothesis 1 ≤ m; reason: for m = 0 the factor log(2[m(M+1)]^r/δ) is log 0, undefined; the hypothesis only excludes this undefined case
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Theorem 11, p. 15

import Mathlib
import Definitions.hex_ca.hex_2d.Def_CVShadowTomo_Estimators

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

/-- Theorem 11 (arXiv:2211.07578v2, p. 15; corrected: the heterodyne estimate pairs `χ̃_{n₂n₁}`
with the complex conjugate of the shadow's characteristic function, as in (67)/(69), and the
heterodyne POVM is `|x⟩⟨x| d^{2m}x/(2π)^m`). CV classical shadows via local heterodyne detection.
Let `ρ` be a state of `m ≥ 1` modes, `r ∈ ℕ`, `0 ≤ α < n`, `ε > 0`, `δ ∈ (0, 1)`, with
`E_r^{(n)} < ∞`, and `0 < η < R` with a smooth cutoff `ξ_{η,R}` (75). Let `M` be the least
`M′ ∈ ℕ` with `η² > 2M′²` and `2(1+M′)^{(α−n)/2} E_r^{(n)} + δ₀(η, M′, α/2, r) ≤ ε/2` (101) (such
an `M′` is assumed to exist). Each round is one heterodyne measurement of `ρ`;
`σ_A^{(N)}(M) = (1/N) Σ_i Σ_{n₁,n₂} ρ̂^{(i)}(Z̃_{n₂n₁}) |n₁⟩⟨n₂|`, `Σ̃_r^{(α)}(M, R) = ‖K_r(M, R)‖_∞`.
* If `N` is at least the bracket of (102) at this `η`, then with probability at least `1 − δ`,
  every region `A` with `|A| ≤ r` has `‖σ_A^{(N)}(M) − ρ_A‖₁^{(α)} ≤ ε` (103).
* If `N` is at least the bracket of (104) at this `η`, then for every family of `L` observables
  `O_j = H^{α/2} B_j H^{α/2}` on regions `A_j` with `|A_j| ≤ r` and `‖B_j‖_∞ ≤ 1`, with
  probability at least `1 − δ`, `max_j |Tr[O_j(σ_{A_j}^{(N)}(M) − ρ_{A_j})]| ≤ ε` (105).
Both are stated as: the probability of the failure event is at most `δ`. -/
theorem theorem_11 {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (ρ : State (Occ (Fin m)))
    (α n ε δ : ℝ) (hα : 0 ≤ α) (hαn : α < n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hE : momentMax ρ.coefficients r n < ⊤)
    (η R : ℝ) (hη : 0 < η) (hηR : η < R) (ξ : ℝ × ℝ → ℝ) (hξ : IsCutoff η R ξ)
    (hM : (mHetSet η α n (momentMax ρ.coefficients r n).toReal ε r).Nonempty) :
    (∀ N : ℕ,
      sampleBoundHet (mHet η α n (momentMax ρ.coefficients r n).toReal ε r) r ε
          (sigmaHet ξ α r (mHet η α n (momentMax ρ.coefficients r n).toReal ε r) R)
          (momentMax ρ.coefficients r α).toReal
          (delta0 η (mHet η α n (momentMax ρ.coefficients r n).toReal ε r) (α / 2) r)
          (2 * ((m : ℝ) * ((mHet η α n (momentMax ρ.coefficients r n).toReal ε r : ℝ) + 1)) ^ r) δ
        ≤ N →
      Measure.pi (fun _ : Fin N => hetLaw ρ.coefficients)
        {ω | ∃ A : Finset (Fin m), A.card ≤ r ∧
          ENNReal.ofReal ε <
            wNorm α (hetSigma ξ (mHet η α n (momentMax ρ.coefficients r n).toReal ε r) A ω -
              reduce A ρ.coefficients)} ≤ ENNReal.ofReal δ) ∧
    (∀ (L : ℕ) (A : Fin L → Finset (Fin m)) (B : (j : Fin L) → Op (A j)),
      (∀ j, (A j).card ≤ r) → (∀ j, IsHermitianOp (B j) ∧ IsContraction (B j)) →
      ∀ N : ℕ,
        sampleBoundHet (mHet η α n (momentMax ρ.coefficients r n).toReal ε r) r ε
            (sigmaHet ξ α r (mHet η α n (momentMax ρ.coefficients r n).toReal ε r) R)
            (momentMax ρ.coefficients r α).toReal
            (delta0 η (mHet η α n (momentMax ρ.coefficients r n).toReal ε r) (α / 2) r)
            (2 * (L : ℝ) * ((mHet η α n (momentMax ρ.coefficients r n).toReal ε r : ℝ) + 1) ^ r) δ
          ≤ N →
        Measure.pi (fun _ : Fin N => hetLaw ρ.coefficients)
          {ω | ∃ j : Fin L, ε < ‖obsPair α (B j)
              (hetSigma ξ (mHet η α n (momentMax ρ.coefficients r n).toReal ε r) (A j) ω -
                reduce (A j) ρ.coefficients)‖} ≤ ENNReal.ofReal δ) := by sorry

end CVShadowTomo
