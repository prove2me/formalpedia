-- Prove2me | Theorems.hex_7b.hex_ae.Thm_LocalDecodersFT_theorem_6_9
-- name    : LocalDecodersFT.theorem_6_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:43.280394+00:00
-- url     : https://prove2.me/theorems/7bae8451-c611-5aee-866a-27061a8d55a4
-- title:
--   Theorem 6.9 — surface-code state injection with a rising absorbing region
-- statement:
--   There exist constants $p^*,c,c_r,C',\alpha>0$, a positive integer $t_0$, sparsity parameters $(\beta,\gamma,n)$ satisfying (2.2), positive integers $q,q_s$, a drift period $q_d>0$ and constants $M\ge1$, $c_{\mathrm{inj}}>0$ such that Theorem 6.1 holds with these constants and, in addition, the following holds.
--
--   Consider the surface-code streaming decoder running the state-injection protocol in the $Z$-type sector with $K=k_L$ slices, under $p$-bounded bit-flip noise on data qubits and $Z$-measurements with $p<p^*/2$, and with cleanout constant $c_r$. Let $\mathcal B_{\mathrm{inj}}$ be the event that the diagnostic history contains a cluster of level at least $k_L$ that occurs during injection. For any diagnostic time $T\ge T_{\mathrm{inj}}$:
--   1. $\mathbb P[\mathcal B_{\mathrm{inj}}]\le C'\exp(-c_{\mathrm{inj}}L^\alpha)$;
--   2. on $\mathcal B_{\mathrm{inj}}^c$, no rejection flag is raised, Definitions 6.7-6.8 are well defined, and on the frame checks
--   $$\partial R_{\mathrm{inj}}=\psi_{\mathrm{true}}\oplus\psi_{\mathrm{inj}};$$
--   3. $\mathbb P[\mathcal B_{\mathrm{inj}}^c\cap\mathrm{Fail}_{\mathrm{inj}}(T)]\le T\,C'\exp(-c_{\mathrm{inj}}L^\alpha)$.
--
--   After injection, the encoded state is protected exactly as in the memory setting.
--
--   Differences from the source:
--   - reading: the injection geometry of Fig. 15 (q⋆, X̄, Z̄, Q_X, Q_Z) → q⋆ = e_x(1, L), X̄ the top row of horizontal qubits, Z̄ the left column, Q_X the qubits on or beyond the diagonal through q⋆ on the side of X̄; Fig. 15 reflected in that diagonal; reason: the reflection makes the decoded defects condense at ±x as in the surface patch of Section 5.3; γ_X ⊆ Q_X and γ_Z ⊆ Q_Z as in the paper
--   - reading: uniform drift toward the frame region (û normal to the condensing boundaries) → D(i) = i + ŷ when i + ŷ is a check, flipping e_y(i + ŷ); coinciding defects resolved by parity with the minimum timer; messages combined by OR with the minimum timer; reason: the printed rule (p. 71) with v̂ = ŷ; defect parity is the paper's candidate convention
--   - reading: "all notions in Definitions 6.7 and 6.8 are well-defined"; "absorbed" → decoupling of the frame change over injection-affected clusters; a single-cluster run absorbs a defect candidate or discards a message at a frame site before T_inj; reason: as for Theorem 6.6
--   - reading: no rejection flag is raised → the rejection flag is false at time T_inj; reason: the flag is raised only during injection
--   - reading: k_L: the smallest k such that a single-cluster history of initial diameter w_k can expand to support a logical operator or prevent termination → the smallest k such that some single-cluster history of diameter ≤ w_k, run alone with k+1 slices (slice k the back wall) and read out, still holds a defect after cleanout or has an activity region whose spatial projection contains the support of a non-trivial X-logical; reason: the paper's definition is informal (p. 58); this is the reading the proof of Theorem 6.1 uses (single-cluster runs with slice k as back wall)
--   - reading: logical failure: defects remain after cleanout, or correction and accumulated error differ by a non-trivial logical operator → defects remain after ⌈c_r L⌉ cleanout steps, or correction + E_T is not an X-type stabilizer; reason: with no defects left the residual has trivial syndrome, so not being a stabilizer means being a non-trivial logical
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 6.9, p. 72

import Mathlib
import Definitions.hex_be.hex_08.Def_LocalDecodersFT_Wall

namespace LocalDecodersFT

/-- Theorem 6.9 (state injection with a rising absorbing region; arXiv:2609.11457v2, pp. 72-73).
There exist constants `p*, c, c_r, C', α > 0`, a positive integer `t₀`, sparsity parameters
`(β, γ, n)` satisfying (2.2), positive integers `q, q_s`, a drift period `q_d > 0` and constants
`M ≥ 1`, `c_inj > 0` such that both Theorem 6.1 (`LifetimeBound`) and the following hold with these
constants: for the surface-code streaming decoder running the state-injection protocol in the
`Z`-type sector, `p`-bounded noise with `p < p*/2`, `K = k_L`, cleanout constant `c_r` and a
diagnostic at any time `T ≥ T_inj`: `P[ℬ_inj] ≤ C' exp(−c_inj L^α)`; on `ℬ_inj^c` no rejection
flag is raised, Definitions 6.7-6.8 are well defined and `∂R_inj = ψ_true ⊕ ψ_inj`; and
`P[ℬ_inj^c ∩ Fail_inj(T)] ≤ T C' exp(−c_inj L^α)`. -/
theorem theorem_6_9 :
    ∃ (pstar c cr C' α : ℝ) (t0 : ℕ) (β γ : ℝ) (n q qs qd : ℕ) (M cinj : ℝ),
      0 < pstar ∧ 0 < c ∧ 0 < cr ∧ 0 < C' ∧ 0 < α ∧ 0 < t0 ∧ SparsityParams β γ n ∧
      0 < q ∧ 0 < qs ∧ 0 < qd ∧ 1 ≤ M ∧ 0 < cinj ∧
      LifetimeBound pstar c cr C' α t0 β n q qs ∧
      InjectionBound pstar cr C' α t0 β γ n q qs qd M cinj := by sorry

end LocalDecodersFT
