-- Prove2me | Theorems.hex_69.hex_6e.Thm_KeylQIT_Cloning_eq_7_19
-- name    : KeylQIT.Cloning.eq_7_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:04.289259+00:00
-- url     : https://prove2.me/theorems/696e4d56-4799-5ce5-aa3f-dbe2e4c3f9eb
-- title:
--   Equations (7.18)–(7.19) (corrected: left side of (7.18) is $F(\bar T)$; UNOT as $\sigma\mapsto\sigma^\perp$): full symmetrization does not decrease any figure of merit $F_{\#,\natural}$
-- statement:
--   Let $\mathcal H=\mathbb C^d$ and let $T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H^{\otimes N})$ be a channel, with full symmetrization $\bar T=\frac1{N!M!}\sum_{p\in S_N}\sum_{q\in S_M}\int_{U(d)}\alpha_p\beta_q\gamma_U(T)\,dU$ (7.16). Then
--   $$F_{c,1}(\bar T)\ge F_{c,1}(T),\quad F_{c,\rm all}(\bar T)\ge F_{c,\rm all}(T),\quad F_{R,1}(\bar T)\ge F_{R,1}(T),\quad F_{R,\rm all}(\bar T)\ge F_{R,\rm all}(T)$$
--   for every noise parameter $\vartheta\in\mathbb R$ of $R^*\sigma=\vartheta\sigma+(1-\vartheta)1/d$; and for qubits ($d=2$), with the universal NOT $\Theta\sigma=\sigma^\perp$, $F_{\theta,1}(\bar T)\ge F_{\theta,1}(T)$ and $F_{\theta,\rm all}(\bar T)\ge F_{\theta,\rm all}(T)$.
--
--   Differences from the source:
--   - correction: left side of (7.18) $F_{\#,\natural}(T)$ → $F_{\#,\natural}(\bar T)$; reason: the sentence introducing (7.18) says the figure of merit "can not decrease if we replace $T$ by $\bar T$", and (7.18) displays $F$ of the average $\bar T$ (7.16); as printed the chain would read $F(T)\ge F(T)$
--   - correction: (7.7) $\Theta\psi=\bar\alpha|0\rangle-\bar\beta|1\rangle$ → $\Theta\sigma=\sigma^\perp=1-\sigma$; reason: the printed map fixes $|0\rangle$, contradicting the same sentence ("maps each pure qubit state $\sigma$ to its orthocomplement $\sigma^\perp$", ref. [36]); the UNOT of [36] is $\psi\mapsto\bar\beta|0\rangle-\bar\alpha|1\rangle$, whose projection is $1-\sigma$, and only this map is unitarily covariant as (7.14) requires
--   - reading: (7.2), (7.5), (7.8) $\inf_{j=1,\dots,N}$ → $j$ ranges over the $M$ output sites; reason: $\sigma^{(j)}\in\mathcal B(\mathcal H^{\otimes M})$ (7.1) is defined for $j\le M$
--   - reading: the chain (7.18)–(7.19) → its conclusion $F_{\#,\natural}(\bar T)\ge F_{\#,\natural}(T)$; reason: the intermediate average and the equality with $F(T)$ are the invariances (7.11)–(7.14), stated separately in the text; the claim of the passage is the inequality
--   - generalization: the depolarizing channel (7.4) → every real $\vartheta$; reason: the invariances (7.11)–(7.15) and the concavity argument hold for every $\vartheta$; the book's channels are the special cases
--   - encoding: $dU$ normalized left-invariant Haar measure on $U(d)$ → published `MixedCloning.Optimal.haar d`, operator-valued integral taken entrywise; reason: the normalized Haar measure; entrywise integration is the integral of matrices
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equations (7.18)–(7.19) (symmetrization does not decrease the figures of merit), p. 96

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_46.hex_df.Def_KeylQIT_Cloning_Basic
import Definitions.hex_bd.hex_1a.Def_KeylQIT_Cloning_Symmetrization

open MixedCloning.Optimal

namespace KeylQIT.Cloning

/-- Keyl, arXiv:quant-ph/0202122v1, Equations (7.18)–(7.19), p. 96 (corrected: left side of (7.18)
is `F(T̄)`; UNOT as `σ ↦ σ^⊥`). Full symmetrization does not decrease any figure of merit: for
every channel `T : B(H^{⊗M}) → B(H^{⊗N})`, `H = ℂ^d`, and its symmetrization
`T̄ = (1/(N! M!)) Σ_p Σ_q ∫ α_p β_q γ_U(T) dU` (7.16),
`F_{#,♮}(T) ≤ F_{#,♮}(T̄)` for `♮ ∈ {1, all}` and `# = c`, `# = R` (every noise parameter `ϑ` of
the depolarizing channel (7.4)), and, on qubits, `# = θ` with the universal NOT. -/
theorem eq_7_19 :
    (∀ (d N M : ℕ) (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)), IsChannel T →
      Fc1 T ≤ Fc1 (symmetrize T) ∧ FcAll T ≤ FcAll (symmetrize T) ∧
      ∀ ϑ : ℝ, FR1 ϑ T ≤ FR1 ϑ (symmetrize T) ∧ FRAll ϑ T ≤ FRAll ϑ (symmetrize T)) ∧
    (∀ (N M : ℕ) (T : Op (Word (Fin 2) M) → Op (Word (Fin 2) N)), IsChannel T →
      Ftheta1 T ≤ Ftheta1 (symmetrize T) ∧ FthetaAll T ≤ FthetaAll (symmetrize T)) := by sorry

end KeylQIT.Cloning
