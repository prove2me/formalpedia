-- Prove2me | Theorems.hex_9b.hex_07.Thm_DupuisDecoupling_SideInfo_inequality_4_17
-- name    : DupuisDecoupling.SideInfo.inequality_4_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:41.963264+00:00
-- url     : https://prove2.me/theorems/9b072077-f930-5027-b8f9-c8f02544ea1f
-- title:
--   Inequality (4.17) — single-letterization step of the converse of Theorem 4.5
-- statement:
--   Let $(\mathcal N^{A'S\to C},|\phi\rangle^{SS'})$ be a quantum channel with side information at the transmitter, $\mathcal E^{M_n\tilde A_nS'^n\to A'^n}$ a CPTP encoder with $|R_n|=|M_n|=m\ge1$, $|\tilde A_n|=|B_n|=k\ge1$, $\sigma=\mathcal E(\Phi^{R_nM_n}\otimes\Phi^{\tilde A_nB_n}\otimes(\phi^{SS'})^{\otimes n})$, $\omega(i)=(\mathcal N^{\otimes i}\otimes\mathbb I^{\otimes n-i})(\sigma)$, $\omega=\mathcal N^{\otimes n}(\sigma)$ and $X(i)=R_nB_nC^{i-1}S^n_{i+1}$. Then
--   $$I(R_nB_n;C^n)_\omega-I(R_nB_n;S^n)_\sigma\le\sum_{i=1}^n\big\{I(X(i);C_i)_{\omega(i)}-I(X(i);S_i)_{\omega(i-1)}\big\}.$$
--
--   Differences from the source:
--   - reading: the channel N^{A′S→C} is a "superoperator" (p. 57), called a "quantum channel" in the theorem → N is a CPTP linear map (hypothesis IsCPTP N); reason: the theorem calls (N, φ) a quantum channel, a trace-preserving superoperator (p. 8); the chapter evaluates entropies of N(σ) as states; the brief records CPTP as a standing assumption
--   - generalization: the encoder of an arbitrary code with log|R_n| = log|M_n| = nQ, |Ã_n| = |B_n| = 2^{nE} and error ⩽ ε (p. 65) → any CPTP encoder E with arbitrary dimensions m, k ⩾ 1; no decoder and no error condition; reason: (4.17) involves only σ = E(…) and the channel; the thesis code is the special case m = 2^{nQ}, k = 2^{nE}
--   - encoding: ω(i) on R_nB_nC^iA′^n_{i+1}S^n_{i+1}, copies 1, …, n → stageState N σ i: ω(i) with A′ traced out on copies i+1, …, n, copies indexed 0, …, n−1, X(i) and C_i/S_i read off by coordinate maps; reason: every mutual information in (4.17) is a function of this marginal; no instance changes
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Inequality (4.17) (proof of Theorem 4.5), p. 66

import Mathlib
import Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic
import Definitions.hex_8d.hex_5f.Def_DupuisDecoupling_SideInfo_Coding

set_option autoImplicit false

namespace DupuisDecoupling.SideInfo

/-- **Inequality (4.17)** (proof of Theorem 4.5), Dupuis, arXiv:1004.1641v1, p. 66. For a code of
block length `n` with encoder `E^{M_nÃ_nS′ⁿ→A′ⁿ}` (CPTP), `|R_n| = |M_n| = m`,
`|Ã_n| = |B_n| = k`, let `σ = E(Φ^{R_nM_n} ⊗ Φ^{Ã_nB_n} ⊗ (φ^{SS′})^{⊗n})`,
`ω(i) = (N^{⊗i} ⊗ I^{⊗n−i})(σ)`, `ω = ω(n)`, and `X(i) = R_nB_nC^{i−1}S^n_{i+1}`. Then
`I(R_nB_n; Cⁿ)_ω − I(R_nB_n; Sⁿ)_σ ⩽ Σ_{i=1}^n {I(X(i); C_i)_{ω(i)} − I(X(i); S_i)_{ω(i−1)}}`.

Copies are indexed `0, …, n−1` (`i : Fin n` is copy `i + 1` of the page); `stageState N σ j` is
`ω(j)` on `R_nB_n × (C^{u<j} × S^{u⩾j})`. -/
theorem inequality_4_17 {A' S S' C : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (hN : IsCPTP N)
    (φ : S × S' → ℂ) (hφ : IsUnitVector φ) (n m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (E : Matrix ((Fin m × Fin k) × (Fin n → S')) ((Fin m × Fin k) × (Fin n → S')) ℂ →ₗ[ℂ]
      Matrix (Fin n → A') (Fin n → A') ℂ) (hE : IsCPTP E) :
    let σ := encodedState φ E
    mutualInfoSplit (fun p => p.1) (fun p => p.2) (stageState N σ n) -
        mutualInfoSplit (fun p => p.1) (fun p => p.2) (stageState N σ 0) ≤
      ∑ i : Fin n,
        (mutualInfoSplit
            (fun p : (Fin m × Fin k) × (({u : Fin n // u.val < i.val + 1} → C) ×
                ({u : Fin n // i.val + 1 ≤ u.val} → S)) =>
              (p.1, (fun u : {u : Fin n // u.val < i.val} =>
                p.2.1 ⟨u.1, Nat.lt_succ_of_lt u.2⟩), p.2.2))
            (fun p => p.2.1 ⟨i, Nat.lt_succ_self _⟩)
            (stageState N σ (i.val + 1)) -
          mutualInfoSplit
            (fun p : (Fin m × Fin k) × (({u : Fin n // u.val < i.val} → C) ×
                ({u : Fin n // i.val ≤ u.val} → S)) =>
              (p.1, p.2.1, (fun u : {u : Fin n // i.val + 1 ≤ u.val} =>
                p.2.2 ⟨u.1, Nat.le_of_succ_le u.2⟩)))
            (fun p => p.2.2 ⟨i, le_refl _⟩)
            (stageState N σ i.val)) := by sorry

end DupuisDecoupling.SideInfo
